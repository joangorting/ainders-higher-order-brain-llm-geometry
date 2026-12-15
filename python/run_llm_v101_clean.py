#!/usr/bin/env python3
"""
Track B v1.0.1 Clean Deduplicated LLM Audit + B3 Bin-4 Token Disaggregation + 11-Seed Split Sensitivity.
Fixes the v1.0.0 WikiText-103 heading regex:
  - Requires blank lines before and after top-level '= Title =' headings
    (preserving genuine titles with internal '=' like '= E = MC ² ( Mariah Carey album ) =').
  - Deduplicates by normalized title AND opening paragraph BEFORE train/eval splitting (28,230 articles).
  - Also records exact 33-token-prefix deduplication sensitivity & 11-seed paired split sensitivity.
  - Fixes gamma_train / gamma_eval sign convention to even-minus-odd (+PARITY_SIGNS), matching gamma_lc.
  - Archives ordered row SHA-256 digests, per-stratum 32-cell integer count tables, and exact Bin-4 per-token breakdown.
"""
import hashlib
import json
import math
import os
import time
from collections import Counter
import numpy as np
from scipy.stats import chi2, norm
import torch
from datasets import load_dataset
from transformers import AutoConfig, AutoModel, AutoTokenizer

DEVICE = "mps" if torch.backends.mps.is_available() else ("cuda" if torch.cuda.is_available() else "cpu")
BATCH_SIZE = 128
MAX_LEN = 40
FIXED_POS = 32
PRIMARY_SEED = 20261215
SENSITIVITY_SEEDS = list(range(20261215, 20261226))  # 11 seeds matching MacBook Astra 72

BITS_32 = np.array([[(idx >> (4 - j)) & 1 for j in range(5)] for idx in range(32)], dtype=np.float64)
PARITY_SIGNS = np.array([1 if bin(idx).count("1") % 2 == 0 else -1 for idx in range(32)], dtype=np.int64)


def exact_conditional_binary_test(cnt_32, psi_train=None, null_psi=0.0):
    n = np.asarray(cnt_32, dtype=np.int64).reshape(32)
    even_m = (PARITY_SIGNS == 1)
    odd_m = (PARITY_SIGNS == -1)
    k_min = -int(np.min(n[even_m]))
    k_max = int(np.min(n[odd_m]))
    ks = np.arange(k_min, k_max + 1, dtype=np.int64)
    logw = np.empty(len(ks), dtype=np.float64)
    for i, k in enumerate(ks):
        nk = n + PARITY_SIGNS * k
        logw[i] = -sum(math.lgamma(int(v) + 1) for v in nk) + null_psi * float(k)
    m = float(np.max(logw))
    w = np.exp(logw - m)
    p0 = w / np.sum(w)
    idx0 = -k_min
    l0 = float(logw[idx0])
    p_fisher = float(np.sum(p0[logw <= l0 + 1e-12]))
    k_mean = float(np.sum(p0 * ks))
    k_var = max(0.0, float(np.sum(p0 * (ks - k_mean) ** 2)))
    k_sd = math.sqrt(k_var)
    cond_z = float((0.0 - k_mean) / max(k_sd, 1e-15))

    out = {
        "n_obs": int(np.sum(n)),
        "k_range": [int(k_min), int(k_max)],
        "obs_shift_k": float(-k_mean),
        "null_var_k": float(k_var),
        "cond_z": cond_z,
        "p_fisher_exact": p_fisher,
    }
    if psi_train is not None:
        tilt = float(psi_train) - float(null_psi)
        terms = (logw - m) + tilt * ks
        tm = float(np.max(terms))
        log_denom = tm + math.log(float(np.sum(np.exp(terms - tm)))) - math.log(float(np.sum(w)))
        log_E = -log_denom
        out["psi_train"] = float(psi_train)
        out["log_E_cond"] = float(log_E)
        out["E_cond"] = float(math.exp(min(log_E, 700.0)))
        out["p_evalue_cond"] = float(min(1.0, math.exp(-max(log_E, -700.0))))
    return out


def exact_ipf_q4(P, max_iter=8000, tol=1e-14):
    K = P.shape[0]
    P_pos = np.clip(P, 0.0, None)
    s = P_pos.sum()
    if s <= 0:
        return np.full_like(P_pos, 1.0 / (K ** 5)), 0.0, 0
    P_pos = P_pos / s
    targets = [P_pos.sum(axis=ax, keepdims=True) for ax in range(5)]
    Q = np.full_like(P_pos, 1.0 / (K ** 5), dtype=np.float64)
    for ax in range(5):
        Q = np.where(targets[ax] > 0, Q, 0.0)
    Q /= Q.sum()
    for it in range(max_iter):
        max_err = 0.0
        for ax in range(5):
            cur = Q.sum(axis=ax, keepdims=True)
            err = float(np.max(np.abs(cur - targets[ax])))
            if err > max_err:
                max_err = err
            Q *= np.where(cur > 0, targets[ax] / np.maximum(cur, 1e-300), 0.0)
        if max_err < tol:
            break
    Q /= Q.sum()
    final_err = max(float(np.max(np.abs(Q.sum(axis=ax, keepdims=True) - targets[ax]))) for ax in range(5))
    return Q, final_err, it + 1


def kl_nats(P, Q):
    mask = P > 0
    return float(np.sum(P[mask] * np.log(P[mask] / np.maximum(Q[mask], 1e-300))))


def fit_latent_class_bernoulli(cnt_32, M=2, n_restarts=20, max_iter=500, tol=1e-11):
    n = np.asarray(cnt_32, dtype=np.float64).reshape(32)
    N = float(n.sum())
    P_emp = n / N
    rng = np.random.default_rng(1000 + M)
    best_ll = -1e300
    best_params = None

    for _ in range(n_restarts):
        pi = rng.dirichlet(np.ones(M))
        theta = rng.uniform(0.15, 0.85, size=(M, 5))
        prev_ll = -1e300
        for _it in range(max_iter):
            log_p_xc = (
                BITS_32 @ np.log(np.clip(theta.T, 1e-12, 1.0 - 1e-12))
                + (1.0 - BITS_32) @ np.log(np.clip(1.0 - theta.T, 1e-12, 1.0 - 1e-12))
            )
            log_joint = log_p_xc + np.log(np.clip(pi, 1e-12, 1.0))[None, :]
            m_row = np.max(log_joint, axis=1, keepdims=True)
            log_px = m_row[:, 0] + np.log(np.sum(np.exp(log_joint - m_row), axis=1))
            ll = float(np.sum(n * log_px))
            if abs(ll - prev_ll) < tol:
                break
            prev_ll = ll
            resp = np.exp(log_joint - log_px[:, None])
            w_c = n @ resp
            pi = np.clip(w_c / N, 1e-9, 1.0)
            pi /= pi.sum()
            theta = np.clip((resp.T * n[None, :]) @ BITS_32 / np.maximum(w_c[:, None], 1e-12), 1e-6, 1.0 - 1e-6)
        if prev_ll > best_ll:
            best_ll = prev_ll
            best_params = (pi.copy(), theta.copy())

    pi, theta = best_params
    p_xc = np.exp(
        BITS_32 @ np.log(np.clip(theta.T, 1e-12, 1.0 - 1e-12))
        + (1.0 - BITS_32) @ np.log(np.clip(1.0 - theta.T, 1e-12, 1.0 - 1e-12))
    )
    P_lc = p_xc @ pi
    P_lc /= P_lc.sum()
    Q4_lc, err_lc, _ = exact_ipf_q4(P_lc.reshape(2, 2, 2, 2, 2))
    I5_lc = kl_nats(P_lc.reshape(2, 2, 2, 2, 2), Q4_lc)
    psi_lc = float(np.sum(PARITY_SIGNS * np.log(np.maximum(P_lc, 1e-300))))
    gamma_lc = float(np.sum(P_lc * PARITY_SIGNS))
    return {
        "M": M,
        "pi": [float(v) for v in pi],
        "theta": [[float(x) for x in row] for row in theta],
        "I5_lc": float(I5_lc),
        "psi_lc": float(psi_lc),
        "gamma_lc": float(gamma_lc),
        "ipf_err_lc": float(err_lc),
        "kl_train_to_lc": kl_nats(P_emp, P_lc),
        "P_lc": P_lc,
    }


def quantize_with_thresholds(X, thresholds):
    out = np.zeros(X.shape, dtype=np.int64)
    for j in range(5):
        out[:, j] = np.digitize(X[:, j], thresholds[j])
    return out


def empirical_counts(bins, K):
    T = np.zeros((K,) * 5, dtype=np.int64)
    if len(bins) > 0:
        np.add.at(T, (bins[:, 0], bins[:, 1], bins[:, 2], bins[:, 3], bins[:, 4]), 1)
    return T


def load_clean_deduplicated_articles():
    """Blank-line surrounded H1 headings (preserving internal '=' like Mariah Carey E = MC²), deduplicated by title & opening paragraph."""
    ds = load_dataset("Salesforce/wikitext", "wikitext-103-raw-v1", split="train")
    rows = [r["text"].strip() for r in ds]
    n = len(rows)
    raw_arts = []
    cur_title = None
    cur_p = None
    for i, txt in enumerate(rows):
        if not txt:
            continue
        prev_blank = (i == 0 or rows[i - 1] == "")
        next_blank = (i == n - 1 or rows[i + 1] == "")
        is_h1 = (
            prev_blank
            and next_blank
            and txt.startswith("= ")
            and txt.endswith(" =")
            and not txt.startswith("= =")
            and not txt.endswith("= =")
        )
        if is_h1:
            if cur_p is not None:
                raw_arts.append((cur_title or "", cur_p))
            cur_title = txt
            cur_p = None
        elif not txt.startswith("=") and cur_p is None and len(txt) >= 160:
            cur_p = txt
    if cur_p is not None:
        raw_arts.append((cur_title or "", cur_p))

    dedup = []
    seen_titles = set()
    seen_paras = set()
    n_dup_title = 0
    n_dup_para = 0
    for t, p in raw_arts:
        tk = t.strip().lower()
        pk = p.strip()
        if tk in seen_titles:
            n_dup_title += 1
            continue
        if pk in seen_paras:
            n_dup_para += 1
            continue
        seen_titles.add(tk)
        seen_paras.add(pk)
        row_sha = hashlib.sha256((t + "\n" + p).encode("utf-8")).hexdigest()[:16]
        dedup.append((t, p, row_sha))

    meta = {
        "raw_blankline_h1_articles": len(raw_arts),
        "dropped_duplicate_title": n_dup_title,
        "dropped_duplicate_para": n_dup_para,
        "dedup_distinct_articles": len(dedup),
        "ordered_list_sha256": hashlib.sha256("\n".join(x[2] for x in dedup).encode("utf-8")).hexdigest(),
    }
    return dedup, meta


@torch.no_grad()
def extract_fixed_pos32_with_indices(model_id, layer_idx, pretrained, texts, tokenizer):
    if pretrained:
        model = AutoModel.from_pretrained(model_id, dtype=torch.float32)
    else:
        torch.manual_seed(999)
        cfg = AutoConfig.from_pretrained(model_id)
        model = AutoModel.from_config(cfg).to(torch.float32)
    model.eval().to(DEVICE)

    chunks = []
    tok32 = []
    kept_idx = []
    prefix33_hashes = []
    for i in range(0, len(texts), BATCH_SIZE):
        batch = texts[i:i + BATCH_SIZE]
        enc = tokenizer(batch, return_tensors="pt", padding=True, truncation=True, max_length=MAX_LEN)
        attn = enc["attention_mask"]
        valid = (attn.sum(dim=1) > FIXED_POS).numpy()
        if not np.any(valid):
            continue
        ids_v = enc["input_ids"][valid]
        out = model(
            input_ids=ids_v.to(DEVICE),
            attention_mask=attn[valid].to(DEVICE),
            output_hidden_states=True,
        )
        hs = out.hidden_states[layer_idx][:, FIXED_POS, :].detach().cpu().numpy().astype(np.float64)
        chunks.append(hs)
        tok32.append(ids_v[:, FIXED_POS].numpy().astype(np.int64))
        for local_k, orig_i in enumerate(np.where(valid)[0]):
            kept_idx.append(int(i + orig_i))
            p33 = ids_v[local_k, :FIXED_POS + 1].numpy().tobytes()
            prefix33_hashes.append(hashlib.sha256(p33).hexdigest()[:16])
    del model
    if DEVICE == "mps":
        torch.mps.empty_cache()
    elif DEVICE == "cuda":
        torch.cuda.empty_cache()
    return (
        np.concatenate(chunks, axis=0),
        np.concatenate(tok32, axis=0),
        np.array(kept_idx, dtype=np.int64),
        prefix33_hashes,
    )


def extract_centered_features(H_tr, H_ev):
    mu = H_tr.mean(axis=0, keepdims=True)
    Xc_tr = H_tr - mu
    Xc_ev = H_ev - mu
    tot_norm_tr = np.linalg.norm(Xc_tr, axis=1)
    tot_norm_ev = np.linalg.norm(Xc_ev, axis=1)
    step = Xc_tr.shape[1] // 5
    sub_tr = np.stack([np.linalg.norm(Xc_tr[:, i * step:(i + 1) * step], axis=1) for i in range(5)], axis=1)
    sub_ev = np.stack([np.linalg.norm(Xc_ev[:, i * step:(i + 1) * step], axis=1) for i in range(5)], axis=1)
    _, _, Vt = np.linalg.svd(Xc_tr, full_matrices=False)
    W = Vt[:5].T
    for j in range(5):
        k = int(np.argmax(np.abs(W[:, j])))
        if W[k, j] < 0:
            W[:, j] = -W[:, j]
    return (sub_tr, sub_ev), (Xc_tr @ W, Xc_ev @ W), (tot_norm_tr, tot_norm_ev)


def build_frozen_strata(tot_norm_tr, tot_norm_ev, tok_tr, tok_ev):
    dec_cuts = np.quantile(tot_norm_tr, [k / 10.0 for k in range(1, 10)])
    norm10_tr = np.digitize(tot_norm_tr, dec_cuts)
    norm10_ev = np.digitize(tot_norm_ev, dec_cuts)

    freq = Counter(int(t) for t in tok_tr)
    f_tr = np.array([freq.get(int(t), 0) for t in tok_tr], dtype=np.float64)
    f_ev = np.array([freq.get(int(t), 0) for t in tok_ev], dtype=np.float64)
    fq_cuts = np.quantile(f_tr, [0.2, 0.4, 0.6, 0.8])
    tok5_tr = np.digitize(f_tr, fq_cuts)
    tok5_ev = np.digitize(f_ev, fq_cuts)

    n5_cuts = np.quantile(tot_norm_tr, [0.2, 0.4, 0.6, 0.8])
    t3_cuts = np.quantile(f_tr, [1.0 / 3.0, 2.0 / 3.0])
    j15_tr = np.digitize(tot_norm_tr, n5_cuts) * 3 + np.digitize(f_tr, t3_cuts)
    j15_ev = np.digitize(tot_norm_ev, n5_cuts) * 3 + np.digitize(f_ev, t3_cuts)
    return {
        "norm_deciles_10": (norm10_tr, norm10_ev, 10),
        "tok_freq_quintiles_5": (tok5_tr, tok5_ev, 5),
        "joint_norm5_x_tok3_15": (j15_tr, j15_ev, 15),
    }


def run_stratified_test(bins_tr, bins_ev, strata_tr, strata_ev, n_strata, global_psi_tr, save_tables=True):
    per_stratum = []
    tot_shift = 0.0
    tot_var = 0.0
    log_E_global_tilt = 0.0
    log_E_stratum_tilt = 0.0
    for s in range(n_strata):
        m_tr = (strata_tr == s)
        m_ev = (strata_ev == s)
        c_tr = empirical_counts(bins_tr[m_tr], 2).reshape(32)
        c_ev = empirical_counts(bins_ev[m_ev], 2).reshape(32)
        if int(c_ev.sum()) < 20:
            continue
        psi_s = float(np.sum(PARITY_SIGNS * np.log(c_tr + 0.5)))
        res_g = exact_conditional_binary_test(c_ev, psi_train=global_psi_tr)
        res_s = exact_conditional_binary_test(c_ev, psi_train=psi_s)
        tot_shift += res_g["obs_shift_k"]
        tot_var += res_g["null_var_k"]
        log_E_global_tilt += res_g["log_E_cond"]
        log_E_stratum_tilt += res_s["log_E_cond"]
        entry = {
            "stratum": int(s),
            "n_tr": int(c_tr.sum()),
            "n_ev": int(c_ev.sum()),
            "psi_stratum_train": psi_s,
            "obs_shift_k": res_g["obs_shift_k"],
            "null_var_k": res_g["null_var_k"],
            "cond_z": res_g["cond_z"],
            "p_fisher_exact": res_g["p_fisher_exact"],
            "log_E_global_tilt": res_g["log_E_cond"],
            "log_E_stratum_tilt": res_s["log_E_cond"],
        }
        if save_tables:
            entry["counts_train_32"] = [int(v) for v in c_tr]
            entry["counts_eval_32"] = [int(v) for v in c_ev]
        per_stratum.append(entry)
    mh_z = float(tot_shift / math.sqrt(max(tot_var, 1e-15)))
    mh_p2 = float(2.0 * norm.sf(abs(mh_z)))
    return {
        "n_strata_used": len(per_stratum),
        "mh_stratified_z": mh_z,
        "mh_stratified_p_two_sided": mh_p2,
        "product_E_global_tilt": float(math.exp(min(log_E_global_tilt, 700.0))),
        "log_E_global_tilt": float(log_E_global_tilt),
        "p_evalue_global_tilt": float(min(1.0, math.exp(-max(log_E_global_tilt, -700.0)))),
        "product_E_stratum_tilt": float(math.exp(min(log_E_stratum_tilt, 700.0))),
        "log_E_stratum_tilt": float(log_E_stratum_tilt),
        "p_evalue_stratum_tilt": float(min(1.0, math.exp(-max(log_E_stratum_tilt, -700.0)))),
        "per_stratum": per_stratum,
    }


def analyze_probe(X_tr, X_ev, K, strata_dict=None, tok_tr=None, tok_ev=None, tokenizer=None, run_lc=True, save_tables=True):
    n_tr, n_ev = X_tr.shape[0], X_ev.shape[0]
    qs = [k / K for k in range(1, K)]
    th_tr = [np.quantile(X_tr[:, j], qs) for j in range(5)]
    b_tr = quantize_with_thresholds(X_tr, th_tr)
    b_ev = quantize_with_thresholds(X_ev, th_tr)
    cnt_tr = empirical_counts(b_tr, K)
    cnt_ev = empirical_counts(b_ev, K)
    cnt_all = cnt_tr + cnt_ev

    P_ev = cnt_ev / float(n_ev)
    Q4_ev, err_ev, _ = exact_ipf_q4(P_ev)
    I5_ev = kl_nats(P_ev, Q4_ev)
    df = (K - 1) ** 5
    G2_ev = float(2.0 * n_ev * I5_ev)

    P_all = cnt_all / float(n_tr + n_ev)
    Q4_all, err_all, _ = exact_ipf_q4(P_all)
    I5_all = kl_nats(P_all, Q4_all)
    G2_all = float(2.0 * (n_tr + n_ev) * I5_all)

    rec = {
        "K": K, "n_train": int(n_tr), "n_eval": int(n_ev), "n_all": int(n_tr + n_ev),
        "I5_eval": float(I5_ev), "G2_eval": G2_ev, "df": int(df), "p_chi2_eval": float(chi2.sf(G2_ev, df)), "ipf_err_eval": float(err_ev),
        "I5_all": float(I5_all), "G2_all": G2_all, "p_chi2_all": float(chi2.sf(G2_all, df)), "ipf_err_all": float(err_all),
    }
    if K == 2:
        c_tr_flat = cnt_tr.reshape(32)
        c_ev_flat = cnt_ev.reshape(32)
        c_all_flat = cnt_all.reshape(32)
        psi_tr = float(np.sum(PARITY_SIGNS * np.log(c_tr_flat + 0.5)))
        psi_ev = float(np.sum(PARITY_SIGNS * np.log(c_ev_flat + 0.5)))
        cond_ev = exact_conditional_binary_test(c_ev_flat, psi_train=psi_tr)
        cond_all = exact_conditional_binary_test(c_all_flat, psi_train=None)
        if save_tables:
            rec["counts_train_32"] = [int(v) for v in c_tr_flat]
            rec["counts_eval_32"] = [int(v) for v in c_ev_flat]
            rec["counts_all_32"] = [int(v) for v in c_all_flat]
        rec["psi_train"] = psi_tr
        rec["psi_eval"] = psi_ev
        # Fixed sign convention: even-minus-odd (+PARITY_SIGNS), matching gamma_lc
        rec["gamma_train"] = float(np.sum((c_tr_flat / float(n_tr)) * PARITY_SIGNS))
        rec["gamma_eval"] = float(np.sum((c_ev_flat / float(n_ev)) * PARITY_SIGNS))
        rec["exact_cond_eval"] = cond_ev
        rec["exact_cond_all"] = cond_all

        if strata_dict is not None:
            rec["fable_test_a_stratified"] = {}
            for sname, (s_tr, s_ev, n_st) in strata_dict.items():
                rec["fable_test_a_stratified"][sname] = run_stratified_test(
                    b_tr, b_ev, s_tr, s_ev, n_st, psi_tr, save_tables=save_tables
                )

            # B3 Bonus: Disaggregate Bin 4 of tok_freq_quintiles_5 by individual token ID!
            if tok_tr is not None and tok_ev is not None and tokenizer is not None:
                tok5_tr, tok5_ev, _ = strata_dict["tok_freq_quintiles_5"]
                bin4_ids = sorted(set(int(t) for t in tok_tr[tok5_tr == 4]))
                per_tok = []
                for tid in bin4_ids:
                    mt = (tok_tr == tid)
                    me = (tok_ev == tid)
                    ct = empirical_counts(b_tr[mt], 2).reshape(32)
                    ce = empirical_counts(b_ev[me], 2).reshape(32)
                    psi_t = float(np.sum(PARITY_SIGNS * np.log(ct + 0.5)))
                    res_t = exact_conditional_binary_test(ce, psi_train=psi_t) if int(ce.sum()) >= 20 else None
                    per_tok.append({
                        "token_id": int(tid),
                        "token_str": tokenizer.decode([int(tid)]),
                        "n_tr": int(ct.sum()),
                        "n_ev": int(ce.sum()),
                        "psi_train": psi_t,
                        "psi_eval": float(np.sum(PARITY_SIGNS * np.log(ce + 0.5))),
                        "exact_cond_eval": res_t,
                        "counts_train_32": [int(v) for v in ct],
                        "counts_eval_32": [int(v) for v in ce],
                    })
                rec["bin4_individual_tokens"] = per_tok

        if run_lc:
            rec["fable_test_b_latent_class"] = {}
            P_ev_flat = c_ev_flat / float(n_ev)
            for M in (2, 3):
                lc = fit_latent_class_bernoulli(c_tr_flat, M=M, n_restarts=20)
                P_lc = lc.pop("P_lc")
                vs_lc = exact_conditional_binary_test(c_ev_flat, psi_train=psi_tr, null_psi=lc["psi_lc"])
                lc["kl_eval_to_lc"] = kl_nats(P_ev_flat, P_lc)
                lc["eval_I5_over_lc_I5"] = float(I5_ev / max(lc["I5_lc"], 1e-15))
                lc["eval_psi_minus_lc_psi"] = float(psi_ev - lc["psi_lc"])
                lc["exact_cond_vs_lc_null"] = vs_lc
                rec["fable_test_b_latent_class"][f"M{M}"] = lc
    return rec


def main():
    t0 = time.time()
    out_dir = os.path.expanduser("~/openai-math-lab/wave2_hidden_order/v101_clean")
    cache_dir = os.path.join(out_dir, "cache")
    os.makedirs(cache_dir, exist_ok=True)

    dedup_rows, corpus_meta = load_clean_deduplicated_articles()
    print(f"Device: {DEVICE} | Clean deduplicated Wikipedia articles: {len(dedup_rows)} (raw blank-line H1: {corpus_meta['raw_blankline_h1_articles']})", flush=True)
    texts = [r[1] for r in dedup_rows]
    row_hashes = [r[2] for r in dedup_rows]

    specs = [
        ("Qwen2.5-0.5B", "Qwen/Qwen2.5-0.5B", 12),
        ("SmolLM2-360M", "HuggingFaceTB/SmolLM2-360M", 16),
        ("GPT2", "gpt2", 6),
    ]

    extracted = {}
    tokenizers = {}
    for short_name, model_id, layer_idx in specs:
        tok = AutoTokenizer.from_pretrained(model_id)
        if tok.pad_token is None:
            tok.pad_token = tok.eos_token
        tokenizers[short_name] = tok
        for pretrained in [True, False]:
            tag = f"{short_name}_{'Pretrained' if pretrained else 'Untrained'}"
            tm = time.time()
            print(f"\n=== Extracting {tag} (layer {layer_idx}) ===", flush=True)
            H, tok32, kept_idx, p33_hashes = extract_fixed_pos32_with_indices(model_id, layer_idx, pretrained, texts, tok)
            # Deduplicate exact 33-token prefixes conservatively (keep first occurrence in canonical order)
            seen_p33 = set()
            keep_mask = np.zeros(len(kept_idx), dtype=bool)
            for k, ph in enumerate(p33_hashes):
                if ph not in seen_p33:
                    seen_p33.add(ph)
                    keep_mask[k] = True
            n_dropped_p33 = int(np.sum(~keep_mask))
            H = H[keep_mask]
            tok32 = tok32[keep_mask]
            kept_idx = kept_idx[keep_mask]
            print(f"  Kept {len(kept_idx)} rows (dropped {n_dropped_p33} identical 33-tok prefixes) in {time.time() - tm:.1f}s", flush=True)
            np.savez_compressed(
                os.path.join(cache_dir, f"{tag}.npz"),
                H=H.astype(np.float32),
                tok32=tok32,
                kept_idx=kept_idx,
            )
            extracted[tag] = (H, tok32, kept_idx, n_dropped_p33)

    # Intersect surviving article indices across all 3 pretrained models for strictly matched paired split sensitivity
    common_idx = set(extracted["Qwen2.5-0.5B_Pretrained"][2].tolist())
    common_idx &= set(extracted["SmolLM2-360M_Pretrained"][2].tolist())
    common_idx &= set(extracted["GPT2_Pretrained"][2].tolist())
    common_sorted = np.array(sorted(common_idx), dtype=np.int64)
    print(f"\nCommon valid & 33-tok-prefix-unique article intersection across all 3 tokenizers: {len(common_sorted)}", flush=True)

    # Primary split on PRIMARY_SEED = 20261215 over dedup corpus order
    rng0 = np.random.default_rng(PRIMARY_SEED)
    perm0 = rng0.permutation(len(dedup_rows))
    rank0 = np.empty(len(dedup_rows), dtype=np.int64)
    rank0[perm0] = np.arange(len(dedup_rows))
    split_sha = hashlib.sha256(",".join(row_hashes[i] for i in perm0).encode("utf-8")).hexdigest()

    output = {
        "protocol": {
            "version": "v1.0.1-clean-dedup",
            "description": "Strict blank-line H1 WikiText-103 parser (preserving internal '=' titles like Mariah Carey E = MC²), deduplicated by normalized title, opening paragraph, and 33-token prefix BEFORE 50/50 split. Includes per-stratum 32-cell tables, Bin-4 individual token disaggregation, and 11-seed paired split sensitivity.",
            "corpus_meta": corpus_meta,
            "primary_seed": PRIMARY_SEED,
            "primary_perm_sha256": split_sha,
            "common_intersection_rows": int(len(common_sorted)),
            "fixed_pos": FIXED_POS,
            "gamma_convention": "even_minus_odd (+PARITY_SIGNS), matching gamma_lc",
        },
        "results": {},
        "paired_11_seed_sensitivity": {},
    }

    for short_name, model_id, layer_idx in specs:
        tok = tokenizers[short_name]
        for pretrained in [True, False]:
            tag = f"{short_name}_{'Pretrained' if pretrained else 'Untrained'}"
            H, tok32, kept_idx, n_dropped_p33 = extracted[tag]
            order = np.argsort(rank0[kept_idx])
            H_ord = H[order]
            tok_ord = tok32[order]
            n_tr = H_ord.shape[0] // 2
            H_tr, H_ev = H_ord[:n_tr], H_ord[n_tr:]
            tok_tr, tok_ev = tok_ord[:n_tr], tok_ord[n_tr:]

            (sub_tr, sub_ev), (pc_tr, pc_ev), (tn_tr, tn_ev) = extract_centered_features(H_tr, H_ev)
            strata_dict = build_frozen_strata(tn_tr, tn_ev, tok_tr, tok_ev)
            tag_res = {
                "n_total": int(H_ord.shape[0]),
                "n_train": int(H_tr.shape[0]),
                "n_eval": int(H_ev.shape[0]),
                "dropped_33tok_prefix_dups": int(n_dropped_p33),
                "probes": {},
            }
            for obs_name, Xtr, Xev in [("CenteredSubspaceNorms", sub_tr, sub_ev), ("MidTop5PCs", pc_tr, pc_ev)]:
                for K in [2, 3]:
                    key = f"{obs_name}__K{K}"
                    r = analyze_probe(
                        Xtr, Xev, K,
                        strata_dict=strata_dict if K == 2 else None,
                        tok_tr=tok_tr if (K == 2 and pretrained) else None,
                        tok_ev=tok_ev if (K == 2 and pretrained) else None,
                        tokenizer=tok if (K == 2 and pretrained) else None,
                        run_lc=(K == 2),
                        save_tables=True,
                    )
                    tag_res["probes"][key] = r
                    if K == 2:
                        ce = r["exact_cond_eval"]
                        sa_t = r["fable_test_a_stratified"]["tok_freq_quintiles_5"]
                        sa_n = r["fable_test_a_stratified"]["norm_deciles_10"]
                        print(
                            f"  {tag:24s} {key:24s} | n_ev={r['n_eval']} | E_pool={ce['E_cond']:.2e} (p={ce['p_fisher_exact']:.2e}) | "
                            f"TOK5: E_g={sa_t['product_E_global_tilt']:.3e} E_s={sa_t['product_E_stratum_tilt']:.3e} MH_z={sa_t['mh_stratified_z']:+.2f} | "
                            f"NORM10: E_g={sa_n['product_E_global_tilt']:.3e}",
                            flush=True,
                        )
            output["results"][tag] = tag_res

    # 11-seed paired split sensitivity on the common intersection across the 4 headline pretrained probes
    headline_specs = [
        ("GPT2_Pretrained", "MidTop5PCs"),
        ("Qwen2.5-0.5B_Pretrained", "CenteredSubspaceNorms"),
        ("SmolLM2-360M_Pretrained", "CenteredSubspaceNorms"),
        ("SmolLM2-360M_Pretrained", "MidTop5PCs"),
    ]
    # Pre-index common rows per model
    common_maps = {}
    for tag in {"GPT2_Pretrained", "Qwen2.5-0.5B_Pretrained", "SmolLM2-360M_Pretrained"}:
        H, tok32, kept_idx, _ = extracted[tag]
        idx_to_pos = {int(v): p for p, v in enumerate(kept_idx)}
        pos = np.array([idx_to_pos[int(v)] for v in common_sorted], dtype=np.int64)
        common_maps[tag] = (H[pos], tok32[pos])

    sens_rows = []
    n_c = len(common_sorted)
    n_tr_c = n_c // 2
    for seed in SENSITIVITY_SEEDS:
        perm_c = np.random.default_rng(seed).permutation(n_c)
        tr_i, ev_i = perm_c[:n_tr_c], perm_c[n_tr_c:]
        seed_rec = {"seed": int(seed), "n_train": int(n_tr_c), "n_eval": int(n_c - n_tr_c), "probes": {}}
        for tag, obs_name in headline_specs:
            Hc, tokc = common_maps[tag]
            (sub_tr, sub_ev), (pc_tr, pc_ev), (tn_tr, tn_ev) = extract_centered_features(Hc[tr_i], Hc[ev_i])
            Xtr, Xev = (sub_tr, sub_ev) if obs_name == "CenteredSubspaceNorms" else (pc_tr, pc_ev)
            sd = build_frozen_strata(tn_tr, tn_ev, tokc[tr_i], tokc[ev_i])
            r = analyze_probe(Xtr, Xev, 2, strata_dict={"tok_freq_quintiles_5": sd["tok_freq_quintiles_5"]}, run_lc=False, save_tables=False)
            sa_t = r["fable_test_a_stratified"]["tok_freq_quintiles_5"]
            seed_rec["probes"][f"{tag}__{obs_name}"] = {
                "E_pooled": r["exact_cond_eval"]["E_cond"],
                "E_tok_global": sa_t["product_E_global_tilt"],
                "E_tok_separate": sa_t["product_E_stratum_tilt"],
                "mh_z_tok": sa_t["mh_stratified_z"],
            }
        sens_rows.append(seed_rec)

    # Summary statistics across 44 comparisons
    n_attenuated = 0
    n_pool_ge20 = 0
    n_eg_ge20 = 0
    n_all4_eg_lt1 = 0
    n_qwen_es_ge20 = 0
    for sr in sens_rows:
        all4_lt1 = True
        for k, v in sr["probes"].items():
            if v["E_tok_global"] < v["E_pooled"]:
                n_attenuated += 1
            if v["E_pooled"] >= 20.0:
                n_pool_ge20 += 1
            if v["E_tok_global"] >= 20.0:
                n_eg_ge20 += 1
            if v["E_tok_global"] >= 1.0:
                all4_lt1 = False
            if k == "Qwen2.5-0.5B_Pretrained__CenteredSubspaceNorms" and v["E_tok_separate"] >= 20.0:
                n_qwen_es_ge20 += 1
        if all4_lt1:
            n_all4_eg_lt1 += 1

    output["paired_11_seed_sensitivity"] = {
        "n_seeds": len(SENSITIVITY_SEEDS),
        "n_common_rows": int(n_c),
        "summary": {
            "attenuated_E_g_lt_E_pooled": f"{n_attenuated}/44",
            "pooled_E_ge_20": f"{n_pool_ge20}/44",
            "global_tilt_E_g_ge_20": f"{n_eg_ge20}/44",
            "all_four_E_g_lt_1": f"{n_all4_eg_lt1}/11",
            "qwen_norms_separate_tilt_E_s_ge_20": f"{n_qwen_es_ge20}/11",
        },
        "per_seed": sens_rows,
    }

    output["elapsed_sec"] = round(time.time() - t0, 2)
    out_json = os.path.join(out_dir, "llm_v101_clean_dedup.json")
    with open(out_json, "w") as f:
        json.dump(output, f, indent=2)
    with open(os.path.join(out_dir, "ordered_row_hashes_28230.txt"), "w") as f:
        for i, r in enumerate(dedup_rows):
            f.write(f"{i}\t{r[2]}\t{r[0]}\n")
    print(f"\n=== 11-SEED SUMMARY: {output['paired_11_seed_sensitivity']['summary']} ===", flush=True)
    print(f"SAVED {out_json} in {output['elapsed_sec']}s", flush=True)


if __name__ == "__main__":
    main()
