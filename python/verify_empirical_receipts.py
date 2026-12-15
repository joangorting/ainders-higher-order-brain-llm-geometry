"""Deterministic verifier for all 20 Track B empirical JSON receipts (PYTHONOPTIMIZE=1 safe)."""
import hashlib
import json
import math
from pathlib import Path

def require(cond, msg):
    if not cond:
        raise SystemExit(f"RECEIPT VERIFICATION FAILED: {msg}")

def check_rank(p, label):
    require(0.005 <= p <= 1 and abs(200 * p - round(200 * p)) < 1e-10,
            f"{label} is not a rank among 199 draws plus observation")


def check_z(observed, mean, sd, z, label):
    require(sd > 0 and math.isclose((observed - mean) / (sd + 1e-15), z,
                                    rel_tol=1e-10, abs_tol=1e-10), f"{label} z")


def check_position_controls(data):
    probes = {"DepthPC1", "MidCorePC1", "MidSubspaceNorms", "MidTop5PCs"}
    groups = {f"{model}_{run}" for model in ("GPT2", "Qwen25")
              for run in ("Pretrained_Real", "Pretrained_NoPos0", "Untrained_Real")}
    require(set(data) == groups, "Copula-PT model and position groups")
    for group, rows in data.items():
        require(set(rows) == probes, f"{group} probes")
        for probe, r in rows.items():
            label = f"{group}__{probe}"
            t = 15810 if group.endswith("NoPos0") else 15872
            require(r["name"] == label and (r["T"], r["K"], r["B"]) == (t, 3, 199), label)
            require(r["ipf_err_obs"] >= 0 and r["KL5_obs"] >= 0, f"{label} observed fit")
            if probe == "MidTop5PCs":
                require(0 <= r["mean_abs_corr_raw"] < 1e-12, f"{label} PC correlations")
            nulls = r["surrogates"]
            require(set(nulls) == {"RawPT", "CopulaPT"}, f"{label} nulls")
            for null, s in nulls.items():
                tag = f"{label} {null}"
                require(0 <= s["ipf_err_surr"] and 0 < s["ipf_steps_surr"] <= 500, tag)
                for metric in ("KL5", "Gamma", "I3", "I4"):
                    check_z(r[metric + "_obs"], s[metric + "_pt_mean"], s[metric + "_pt_sd"],
                            s[metric + "_z"], f"{tag} {metric}")
                    check_rank(s[metric + ("_p2" if metric == "Gamma" else "_p")], tag)
                if probe in ("DepthPC1", "MidCorePC1"):
                    raw_pre = group.endswith("Pretrained_Real") and null == "RawPT"
                    require(s["KL5_p"] == 0.005 if raw_pre else s["KL5_p"] > 0.05, tag)
                elif group.startswith("Qwen25_Pretrained"):
                    require(s["KL5_p"] == 0.005, tag)
                    require(s["Gamma_p2"] == 0.005 if probe == "MidSubspaceNorms"
                            else s["Gamma_p2"] > 0.05, f"{tag} signed score")


def check_replication(data):
    # Observed KL, surrogate mean, z, upper-tail rank, signed z, two-sided rank.
    # Check all rows at the precision reported in the text, including null results.
    targets = {
        "Qwen25_Pretrained_NoPos0_Sub_K2": (0.00225, 0.00003, 56.35, .005, 8.47, .005),
        "Qwen25_Pretrained_NoPos0_PCs_K2": (0.00003, 0.00003, -0.03, .310, 0.62, .520),
        "Qwen25_Untrained_NoPos0_Sub_K2": (0.00001, 0.00005, -0.52, .625, -0.39, .665),
        "SmolLM2_Pretrained_NoPos0_Sub_K2": (0.00074, 0.00003, 15.58, .005, 4.87, .005),
        "SmolLM2_Untrained_NoPos0_Sub_K2": (0.00002, 0.00014, -0.59, .755, 0.41, .695),
        "SmolLM2_Pretrained_NoPos0_PCs_K2": (0.00007, 0.00004, 0.58, .195, -0.98, .340),
        "SmolLM2_Untrained_NoPos0_PCs_K2": (0.00083, 0.00091, -0.05, .340, -0.92, .340),
        "SmolLM2_Pretrained_NoPos0_Sub_K3": (0.00149, 0.00101, 1.86, .050, 1.94, .055),
        "SmolLM2_Untrained_NoPos0_Sub_K3": (0.00401, 0.00221, 2.72, .020, 0.67, .465),
        "SmolLM2_Pretrained_NoPos0_PCs_K3": (0.00339, 0.00103, 9.42, .005, -0.76, .505),
        "SmolLM2_Untrained_NoPos0_PCs_K3": (0.01077, 0.01395, -0.86, .785, 0.18, .835),
    }
    require(data.keys() == targets.keys(), "NoPos0 replication probes")
    for key, r in data.items():
        require((r["K"], r["B"], r["T"]) == (int(key[-1]), 199, 15810), key)
        observed = (round(r["KL5_obs"], 5), round(r["KL5_cop_mean"], 5),
                    round(r["KL5_cop_z"], 2), r["KL5_cop_p"],
                    round(r["Gamma_cop_z"], 2), r["Gamma_cop_p2"])
        require(observed == targets[key], f"{key} KL or signed comparison")
        check_z(r["KL5_obs"], r["KL5_cop_mean"], r["KL5_cop_sd"], r["KL5_cop_z"], key)
        for field in ("KL5_cop_p", "Gamma_cop_p2", "I3_cop_p", "I4_cop_p"):
            check_rank(r[field], f"{key} {field}")
        require(0 <= r["ipf_err_surr"] < 1e-11 and r["ipf_err_obs"] >= 0, f"{key} fit")
        require((r["ipf_err_obs"] >= 1e-12) == key.endswith("PCs_K3"), f"{key} fit caveat")
    pcs = data["SmolLM2_Pretrained_NoPos0_PCs_K3"]
    require((round(pcs["I3_cop_z"], 1), round(pcs["I4_cop_z"], 1)) == (534.6, 49.3)
            and pcs["I3_cop_p"] == pcs["I4_cop_p"] == .005, "SmolLM2 ternary order ladder")


def check_eeg_fits(rest, clinical, bounds):
    for record, n, bands in ((rest, 100, ("alpha_env", "broadband_raw")),
                             (clinical, 88, ("alpha_8_12Hz_env", "broadband_4_40Hz"))):
        require(record["n_subjects"] == n, f"EEG refit n={n}")
        rows = record["bands"]
        require(set(rows) == {f"{b}_K{k}" for b in bands for k in (2, 3)}, f"EEG bands n={n}")
        for key, r in rows.items():
            err, steps = r["max_ipf_err_Q4"], r["max_ipf_steps_Q4"]
            if key.endswith("K2"):
                require(0 <= err < 1e-13 and 0 < steps < 5000 and
                        0 <= r["max_thm5_err"] < 4e-13, f"{key} binary accuracy")
            else:
                require(1e-13 < err < 5e-7 and steps == 5000 and
                        1e-13 < r["max_thm5_err"] < 6e-5, f"{key} ternary stop")
            if n == 100:
                ratio = r["paired_mean_dOmQ2"] / r["paired_mean_dOmP"]
                require(math.isclose(ratio, r["Q2_share_of_paired_mean_shift"])
                        and 0.94 < ratio < 1.03 and 0 <= r["max_ipf_err_Q2"] < 1e-13,
                        f"{key} paired mean share and Q2 fit")
                for suffix in ("OmP", "OmQ2"):
                    require(0 < r["wilcoxon_p_d" + suffix] < 2e-8, f"{key} paired rank")
            else:
                for suffix in ("OmP", "OmQ2"):
                    require(r["med_" + suffix + "_A"] < r["med_" + suffix + "_C"]
                            and 0 < r["p_A_vs_C_" + suffix] < .001
                            and .30 < r["mmse_rho_" + suffix] < .34
                            and 0 < r["mmse_p_" + suffix] < .004, f"{key} clinical comparison")
    # These are summary checks. The underlying EEG count tables are not shipped.
    panels = {
        ("eegmmidb", "broadband_1_40Hz"): (200, 137, 2.184385e-14, .00317114335),
        ("eegmmidb", "alpha_8_12Hz_env"): (200, 86, .00234680981, .0192702192),
        ("ds004504", "broadband_4_40Hz"): (88, 69, 1.697591e-14, .00087788850),
        ("ds004504", "alpha_8_12Hz_env"): (88, 47, 2.591968e-14, .00608652586),
    }
    for (cohort, band), (n, feasible, median, maximum) in panels.items():
        r = bounds[cohort][band]
        require((r["n_tables"], r["n_feasible_lower"]) == (n, feasible)
                and math.isclose(r["median_bracket_width_nats"], median, rel_tol=1e-6)
                and math.isclose(r["max_bracket_width_nats"], maximum, rel_tol=1e-7)
                and r["median_bracket_width_nats"] <= r["median_I5_upper_nats"] <= r["max_I5_upper_nats"]
                and r["max_bracket_width_nats"] <= r["max_I5_upper_nats"] < .02,
                f"{cohort} {band} weak-duality brackets")


# Lexicographic cell order. A unit step adds one to even cells and subtracts
# one from odd cells. The observed table is the origin of this coordinate.
PARITY = tuple((-1) ** i.bit_count() for i in range(32))


def match(actual, expected, label):
    require(type(actual) in (float, int) and abs(actual - expected) < 1e-10,
            f"{label}: archived {actual!r}, recomputed {expected!r}")


def parity_log(values):
    # Match the eight-lane reduction used to freeze the binary64 tilt.
    # A one-ulp change can move a large exponentiated e-value by > 1e-10.
    terms = [s * math.log(x) for s, x in zip(PARITY, values)]
    lanes = [(terms[i] + terms[i+8]) + terms[i+16] + terms[i+24] for i in range(8)]
    a, b, c, d = (lanes[i] + lanes[i+1] for i in range(0, 8, 2))
    return (a + b) + (c + d)


def fiber(counts, null=0.0):
    """Enumerate the conditional law and return its log e-value function."""
    lo = -min(c for c, s in zip(counts, PARITY) if s == 1)
    hi = min(c for c, s in zip(counts, PARITY) if s == -1)
    shifts = range(lo, hi + 1)
    logw = [null * k - sum(math.lgamma(c + k * s + 1) for c, s in zip(counts, PARITY))
            for k in shifts]
    peak = max(logw)
    weights = [math.exp(v - peak) for v in logw]
    total = math.fsum(weights)
    mean = math.fsum(k * w for k, w in zip(shifts, weights)) / total
    var = math.fsum(w * (k - mean)**2 for k, w in zip(shifts, weights)) / total
    # Inclusive two-sided probability ordering, allowing for floating ties.
    fisher = math.fsum(w for v, w in zip(logw, weights) if v <= logw[-lo] + 1e-12) / total

    def log_value(train):
        tilted = [(v - peak) + (train - null) * k for k, v in zip(shifts, logw)]
        top = max(tilted)
        return math.log(total) - (top + math.log(math.fsum(math.exp(v - top) for v in tilted)))

    stats = {"obs_shift_k": -mean, "null_var_k": var,
             "cond_z": -mean / max(math.sqrt(var), 1e-15), "p_fisher_exact": fisher}
    return [lo, hi], stats, log_value


def check_conditional(counts, row, label, train=None, null=0.0):
    bounds, stats, log_value = fiber(counts, null)
    require(row["n_obs"] == sum(counts) and row["k_range"] == bounds, label)
    for key, value in stats.items():
        match(row[key], value, label + " " + key)
    if train is not None:
        match(row["psi_train"], train, label + " training tilt")
        log_e = log_value(train)
        match(row["log_E_cond"], log_e, label + " log E")
        match(row["E_cond"], math.exp(log_e), label + " E")
        match(row["p_evalue_cond"], min(1., math.exp(-log_e)), label + " inverse E")


def cells(row, split, size, label):
    values = row[f"counts_{split}_32"]
    require(len(values) == 32 and all(type(x) is int and x >= 0 for x in values)
            and sum(values) == size, label + " counts " + split)
    return values


def replay_strata(rows, pooled, train, skip, tag):
    totals = {"train": [0]*32, "eval": [0]*32}
    logs = {"global_tilt": [], "stratum_tilt": []}
    for r in rows:
        label = f"{tag} bin {r['stratum']}"
        tr = cells(r, "train", r["n_tr"], label)
        ev = cells(r, "eval", r["n_ev"], label)
        for split, counts in (("train", tr), ("eval", ev)):
            totals[split] = [x+y for x, y in zip(totals[split], counts)]
        local = parity_log(x + 0.5 for x in tr)
        match(r["psi_stratum_train"], local, label + " tilt")
        _, stats, log_value = fiber(ev)
        for key, value in stats.items():
            match(r[key], value, label + " " + key)
        for key, psi in (("global_tilt", train), ("stratum_tilt", local)):
            value = log_value(psi)
            match(r["log_E_" + key], value, label + " " + key)
            logs[key].append(value)
    for split, sums in totals.items():
        require(all(a <= b if skip else a == b for a, b in zip(sums, pooled[split])),
                tag + " cellwise " + split)
    return logs


def check_strata(groups, model, sizes, label, pooled=None, train=None):
    # Only the historical receipt lacks the stratum tables.
    designs = {"tok_freq_quintiles_5": 5, "norm_deciles_10": 10, "joint_norm5_x_tok3_15": 15}
    require(groups.keys() == designs.keys(), label + " designs")
    for design, n in designs.items():
        group = groups[design]
        rows = group["per_stratum"]
        tag = f"{label} {design}"
        # The 20-observation rule excludes GPT-2 pretrained joint bin 0.
        skip = int(model == "GPT2_Pretrained" and n == 15)
        require([r["stratum"] for r in rows] == list(range(skip, n))
                and group["n_strata_used"] == n - skip, tag + " coverage")
        omitted = (11 if pooled else 12) * skip
        require(sum(r["n_tr"] for r in rows) == sizes[0] - omitted and
                sum(r["n_ev"] for r in rows) == sizes[1] - omitted - skip, tag + " totals")
        for r in rows:
            require(type(r["n_tr"]) is type(r["n_ev"]) is int and r["n_tr"] >= 0 and
                    r["n_ev"] >= 20 and r["null_var_k"] >= 0 and
                    0 <= r["p_fisher_exact"] <= 1 + 1e-14, tag + " stratum")
            sd = math.sqrt(r["null_var_k"])
            match(r["cond_z"], r["obs_shift_k"] / max(sd, 1e-15), tag + " individual z")
        shift = math.fsum(r["obs_shift_k"] for r in rows)
        var = math.fsum(r["null_var_k"] for r in rows)
        z = shift / math.sqrt(max(var, 1e-15))
        match(group["mh_stratified_z"], z, tag + " MH z")
        match(group["mh_stratified_p_two_sided"], math.erfc(abs(z) / math.sqrt(2)), tag + " MH p")
        logs = replay_strata(rows, pooled, train, skip, tag) if pooled else None
        for tilt in ("global_tilt", "stratum_tilt"):
            log_e = sum(logs[tilt]) if logs else math.fsum(r["log_E_" + tilt] for r in rows)
            match(group["log_E_" + tilt], log_e, tag + " log E " + tilt)
            match(group["product_E_" + tilt], math.exp(log_e), tag + " product E " + tilt)
            match(group["p_evalue_" + tilt], min(1., math.exp(-log_e)), tag + " inverse E " + tilt)


def binary_i5(p):
    # Solve the zero-log-odds equation on the probability line, independently of IPF.
    lo = -min(x for x, s in zip(p, PARITY) if s == 1)
    hi = min(x for x, s in zip(p, PARITY) if s == -1)
    for _ in range(80):
        mid = (lo + hi) / 2
        if mid in (lo, hi):
            break
        if parity_log(x + mid * s for x, s in zip(p, PARITY)) < 0:
            lo = mid
        else:
            hi = mid
    return math.fsum(x * math.log(x / (x + mid * s)) for x, s in zip(p, PARITY))


def check_mixtures(probe, counts, train, label):
    # Reconstruct the fitted law from the archived parameters. No EM refit.
    fits = probe["fable_test_b_latent_class"]
    require(set(fits) == {"M2", "M3"}, label + " latent classes")
    for m in (2, 3):
        fit = fits[f"M{m}"]
        pi, theta = fit["pi"], fit["theta"]
        tag = f"{label} M{m}"
        require(fit["M"] == m == len(pi) == len(theta) and all(0 < w < 1 for w in pi)
                and all(len(t) == 5 and all(0 < b < 1 for b in t) for t in theta),
                tag + " parameters")
        match(sum(pi), 1, tag + " prior mass")
        p = [sum(w * math.prod(b if i & (16 >> j) else 1 - b for j, b in enumerate(t))
                 for w, t in zip(pi, theta)) for i in range(32)]
        match(fit["psi_lc"], parity_log(p), tag + " psi")
        match(fit["gamma_lc"], sum(x*s for x, s in zip(p, PARITY)), tag + " gamma")
        match(fit["I5_lc"], binary_i5(p), tag + " I5")
        require(0 <= fit["ipf_err_lc"] < 1e-13, tag + " fit error")
        for split in ("train", "eval"):
            freq = [c / sum(counts[split]) for c in counts[split]]
            kl = math.fsum(x * math.log(x / y) for x, y in zip(freq, p) if x)
            match(fit[f"kl_{split}_to_lc"], kl, tag + " KL " + split)
        match(fit["eval_psi_minus_lc_psi"], probe["psi_eval"] - fit["psi_lc"], tag + " psi gap")
        match(fit["eval_I5_over_lc_I5"], probe["I5_eval"] / max(fit["I5_lc"], 1e-15), tag + " ratio")
        check_conditional(counts["eval"], fit["exact_cond_vs_lc_null"], tag, train, fit["psi_lc"])


def check_tokens(probe, label):
    rows = probe["bin4_individual_tokens"]
    group = probe["fable_test_a_stratified"]["tok_freq_quintiles_5"]["per_stratum"][4]
    require(len({r["token_id"] for r in rows}) == len(rows), label + " token IDs")
    for split, key in (("train", "n_tr"), ("eval", "n_ev")):
        totals = [0]*32
        for row in rows:
            tag = f"{label} token {row['token_id']}"
            counts = cells(row, split, row[key], tag)
            totals = [a+b for a, b in zip(totals, counts)]
            match(row["psi_" + split], parity_log(v + 0.5 for v in counts), tag + " " + split)
            if split == "eval":
                if sum(counts) >= 20:
                    train = parity_log(v + 0.5 for v in row["counts_train_32"])
                    check_conditional(counts, row["exact_cond_eval"], tag, train)
                else:
                    require(row["exact_cond_eval"] is None, tag + " sparse token")
        require(totals == group["counts_" + split + "_32"], label + " token totals " + split)


def check_sensitivity(data):
    qwen = "Qwen2.5-0.5B_Pretrained__CenteredSubspaceNorms"
    keys = {qwen, "GPT2_Pretrained__MidTop5PCs", "SmolLM2-360M_Pretrained__MidTop5PCs",
            "SmolLM2-360M_Pretrained__CenteredSubspaceNorms"}
    seeds = data["per_seed"]
    require(data["n_seeds"] == 11 and data["n_common_rows"] == 28205 and
            [r["seed"] for r in seeds] == list(range(20261215, 20261226)), "paired seeds")
    for r in seeds:
        require((r["n_train"], r["n_eval"]) == (14102, 14103) and
                r["probes"].keys() == keys, "paired probes")
    probes = [p for r in seeds for p in r["probes"].values()]
    require(all(type(p[k]) in (float, int) and math.isfinite(p[k]) and p[k] > 0
                for p in probes for k in ("E_pooled", "E_tok_global", "E_tok_separate")),
            "paired e-values")
    summary = {
        "attenuated_E_g_lt_E_pooled": f"{sum(p['E_tok_global'] < p['E_pooled'] for p in probes)}/44",
        "pooled_E_ge_20": f"{sum(p['E_pooled'] >= 20 for p in probes)}/44",
        "global_tilt_E_g_ge_20": f"{sum(p['E_tok_global'] >= 20 for p in probes)}/44",
        "all_four_E_g_lt_1": f"{sum(all(p['E_tok_global'] < 1 for p in r['probes'].values()) for r in seeds)}/11",
        "qwen_norms_separate_tilt_E_s_ge_20": f"{sum(r['probes'][qwen]['E_tok_separate'] >= 20 for r in seeds)}/11",
    }
    require(summary == data["summary"] and list(summary.values()) ==
            ["44/44", "40/44", "4/44", "1/11", "7/11"], "paired sensitivity counters")
    print("OK: 11 paired splits, 44/44 attenuated, 40/44 pooled and 4/44 global >= 20, "
          "7/11 Qwen norms separate >= 20.")


def check_clean_protocol(protocol, manifest):
    meta = protocol["corpus_meta"]
    require(protocol["version"] == "v1.0.1-clean-dedup" and protocol["fixed_pos"] == 32
            and protocol["primary_seed"] == 20261215 and protocol["common_intersection_rows"] == 28205
            and protocol["gamma_convention"] == "even_minus_odd (+PARITY_SIGNS), matching gamma_lc"
            and (meta["raw_blankline_h1_articles"], meta["dropped_duplicate_title"],
                 meta["dropped_duplicate_para"], meta["dedup_distinct_articles"]) ==
            (28471, 241, 0, 28230), "clean protocol")
    hashes, titles = [], set()
    for i, line in enumerate(manifest.read_text(encoding="utf-8").splitlines()):
        index, digest, title = line.split("\t", 2)
        require(index == str(i) and len(digest) == 16 and
                all(c in "0123456789abcdef" for c in digest), "row manifest")
        hashes.append(digest)
        titles.add(title.strip().lower())
    require(len(titles) == len(set(hashes)) == len(hashes) == 28230 and
            hashlib.sha256("\n".join(hashes).encode()).hexdigest() == meta["ordered_list_sha256"],
            "ordered row hashes")


def check_articles(data, manifest=None):
    protocol = data["protocol"]
    clean = manifest is not None
    if clean:
        check_clean_protocol(protocol, manifest)
        check_sensitivity(data["paired_11_seed_sensitivity"])
        totals = {"Qwen2.5-0.5B": 28218, "SmolLM2-360M": 28217, "GPT2": 28212}
    else:
        require((protocol["total_articles_input"], protocol["fixed_pos"]) == (28954, 32),
                "WikiText-103 protocol")
        totals = {"Qwen2.5-0.5B": 28941, "SmolLM2-360M": 28943, "GPT2": 28934}
    models = {f"{m}_{w}": n for m, n in totals.items() for w in ("Pretrained", "Untrained")}
    require(data["results"].keys() == models.keys(), "article models")
    keys = {f"{name}__K{k}" for name in ("CenteredSubspaceNorms", "MidTop5PCs") for k in (2, 3)}
    for model, n in models.items():
        record = data["results"][model]
        sizes = (n // 2, n - n // 2, n)
        require((record["n_train"], record["n_eval"], record["n_total"]) == sizes
                and record["probes"].keys() == keys, model + " split and probes")
        for key, probe in record["probes"].items():
            label = f"{model} {key}"
            k = int(key[-1])
            require((probe["K"], probe["df"]) == (k, (k - 1)**5) and
                    (probe["n_train"], probe["n_eval"], probe["n_all"]) == sizes, label)
            for split in ("eval", "all"):
                g2 = 2 * probe["n_" + split] * probe["I5_" + split]
                match(probe["G2_" + split], g2, label + " G2 " + split)
                # Chi-square(32) survival is a finite exponential series.
                x = g2 / 2
                p = (math.erfc(math.sqrt(x)) if k == 2 else
                     math.exp(-x) * sum(x**j / math.factorial(j) for j in range(16)))
                match(probe["p_chi2_" + split], p, label + " asymptotic p " + split)
                err = probe["ipf_err_" + split]
                missed = label == "GPT2_Pretrained CenteredSubspaceNorms__K3"
                require(0 <= err < 2e-8 and (err > 1e-13) == missed, label + " IPF " + split)
            if k != 2:
                continue
            counts = {}
            for split, size in zip(("train", "eval", "all"), sizes):
                c = counts[split] = cells(probe, split, size, label)
                if split != "train":
                    match(probe["I5_" + split], binary_i5([v / size for v in c]), label + " I5 " + split)
                if split != "all":
                    # Only v1.0.0 uses odd-positive empirical gamma.
                    sign = 1 if clean else -1
                    match(probe["gamma_" + split], sign * sum(v*s for v, s in zip(c, PARITY)) / size,
                          label + " gamma " + split)
                    psi = parity_log(v + 0.5 for v in c)
                    match(probe["psi_" + split], psi, label + " psi " + split)
                    if split == "train":
                        train = psi
            require(counts["all"] == [a + b for a, b in zip(counts["train"], counts["eval"])],
                    label + " cellwise split")
            check_conditional(counts["eval"], probe["exact_cond_eval"], label + " eval", train)
            check_conditional(counts["all"], probe["exact_cond_all"], label + " all")
            check_strata(probe["fable_test_a_stratified"], model, sizes, label,
                         counts if clean else None, train)
            if clean and model.endswith("_Pretrained"):
                check_tokens(probe, label)
            check_mixtures(probe, counts, train, label)
    version = "v1.0.1 (358 strata replayed)" if clean else "v1.0.0"
    print(f"OK: {version}, 6 article runs, 12 binary eval/all fibers, 36 stratifications, "
          "24 fitted mixtures and 12 ternary summaries (absolute error < 1e-10 for recomputed values).")


def main():
    res = Path(__file__).resolve().parent.parent / "results"
    expected = [
        "main.json", "order_ladder.json", "oinfo_head2head.json",
        "eegmmidb_n100_exact.json", "eegmmidb_blink_controls.json", "eegmmidb_posterior_mechanism.json",
        "ds004504_n88_results.json", "fmri_and_llm_results.json", "llm_trained_vs_untrained.json",
        "qwen25_and_sensitivity_exact_ipf.json", "worm.json",
        "astra62_ipf_bridge.json", "chennu_exact_ipf.json",
        "llm_copula_pt_decisive.json", "llm_3rd_arch_smollm2_copula_pt.json",
        "eegmmidb_n100_exact_ipf_certified.json", "ds004504_n88_exact_ipf_certified.json",
        "astra63_duality_cert_eeg_cohorts.json", "llm_28k_fable_confound8.json",
        "llm_v101_clean_dedup.json",
    ]
    records = {fn: json.loads((res / fn).read_text()) for fn in expected}

    # 1. Chennu Propofol EEG (n=19 held-out)
    main_j = records["main.json"]
    require(len(main_j["participants"]) == 19, "Chennu n=19")
    require(main_j["surrogates"] == 999, "Chennu B=999")
    require(main_j["decision"] == "bounded", "Chennu decision bounded")
    require(len(main_j["participant_changes"]) == 19 and
            all(len(row) == 2 for row in main_j["participant_changes"]), "19 paired reference changes")
    # The array order in brain_study.py is CAR then Cz. Ignore the legacy suffixes.
    for i, key, endpoints in [(0, "Ref0_Cz", (-.0557723, .0479417)),
                              (1, "Ref1_CAR", (-.0400963, .0359627))]:
        changes = sorted(row[i] for row in main_j["participant_changes"])
        require([changes[4], changes[14]] == main_j["interval"][i]
                and changes[9] == main_j["median"][i]
                and (round(changes[3], 7), round(changes[15], 7)) == endpoints,
                f"reference index {i} order statistics")
        omega = records["oinfo_head2head.json"]["refs"][key]["Omega(P) [total 5-ch O-info, nats]"]
        ladder = records["order_ladder.json"]["refs"][key]
        require(math.isclose(ladder["Omega_Q5"]["mod_minus_base_median"], omega["mod_minus_base_median"])
                and round(omega["mod_minus_base_mean"], 8) == (-.00432450, .00477982)[i],
                f"reference index {i} paired changes")
    chennu_ipf = records["chennu_exact_ipf.json"]
    require(chennu_ipf["n_distributions"] == 152, "Chennu 152 distributions")
    require(chennu_ipf["max_ipf_marginal_err"] < 1e-13, "Chennu IPF err < 1e-13")
    require(chennu_ipf["max_theorem5_residual_nats"] < 1e-13, "Chennu Thm5 err < 1e-13")

    # 2. PhysioNet EEGMMIDB (n=100) + Confound Deconstruction
    eeg = records["eegmmidb_n100_exact.json"]
    require(eeg["n_subjects"] == 100, "EEGMMIDB n=100")
    blink = records["eegmmidb_blink_controls.json"]
    post = records["eegmmidb_posterior_mechanism.json"]
    require(len(blink) > 0 and len(post) > 0, "EEGMMIDB mechanism controls non-empty")

    # 3. OpenNeuro ds004504 Alzheimer/FTD/Control (n=88)
    ad = records["ds004504_n88_results.json"]
    require(ad["n_subjects"] == 88, "ds004504 n=88")
    bb = ad["bands"]["broadband_4_40Hz_raw"]["metrics"]
    require(bb["Gaussian_Omega"]["p_A_vs_C"] < 1e-6, "ds004504 broadband Gaussian A vs C p < 1e-6")
    require(bb["Omega_Q2"]["p_A_vs_C"] < 1e-5, "ds004504 broadband Q2 A vs C p < 1e-5")

    # 4. Human fMRI (n=50) + GPT-2 + Qwen2.5-0.5B Trained vs Untrained + Dual-Bin
    require(records["fmri_and_llm_results.json"]["fmri"]["n_subjects"] == 50, "fMRI n=50")
    qw = records["qwen25_and_sensitivity_exact_ipf.json"]
    # Human fMRI exact IPF < 1e-13, NULL in BOTH K=3 and K=2
    for key in ("MSDL_5Net_Pooled_K3", "MSDL_5Net_Pooled_K2"):
        r = qw["fmri_exact_ipf"][key]
        require(r["KL5_p_one_sided"] > 0.25, f"fMRI {key} null KL5")
        require(r["Gamma_p_two_sided"] > 0.15, f"fMRI {key} null Gamma")
        require(r["ipf_err_Q4"] < 1e-13 and r["thm5_err"] < 1e-13, f"fMRI {key} exact IPF < 1e-13")

    # Qwen2.5-0.5B: Pretrained RealText 4/4 K=3 positive (p=0.002), Untrained 6/6 NULL (p > 0.10)
    qpre = qw["qwen25_05b"]["PRETRAINED_Qwen25_RealText"]
    qshuf = qw["qwen25_05b"]["PRETRAINED_Qwen25_ShufTokens"]
    qunt = qw["qwen25_05b"]["UNTRAINED_Qwen25_RealText"]
    for pname in ("DepthPC1_K3", "MidCorePC1_K3", "MidSubspaceNorms_K3", "MidTop5PCs_K3"):
        require(qpre[pname]["KL5_p_one_sided"] <= 0.005, f"Qwen25 pretrained {pname} KL5 sig")
    require(qpre["DepthPC1_K3"]["Gamma"] > 0 and qshuf["DepthPC1_K3"]["Gamma"] < 0, "Qwen25 DepthPC1 syntax sign flip")
    require(qpre["MidCorePC1_K3"]["Gamma"] > 0 and qshuf["MidCorePC1_K3"]["Gamma"] < 0, "Qwen25 MidCorePC1 syntax sign flip")
    for pname, r in qunt.items():
        require(r["KL5_p_one_sided"] > 0.10 and r["Gamma_p_two_sided"] > 0.10, f"Qwen25 untrained {pname} null")

    # GPT-2 cross-corpus + dual-bin + trained vs untrained
    gpt_ctrl = records["llm_trained_vs_untrained.json"]
    by_name = {row["name"]: row for row in gpt_ctrl}
    require(by_name["PRETRAINED_GPT2_RealText__MidCorePC1"]["KL5_p"] <= 0.005, "GPT-2 MidCore pretrained sig")
    require(by_name["UNTRAINED_RandInit_RealText__MidCorePC1"]["KL5_p"] > 0.10, "GPT-2 MidCore untrained null")
    require(by_name["PRETRAINED_GPT2_RealText__DepthPC1"]["Gamma_obs"] < 0 and by_name["PRETRAINED_GPT2_ShufTokens__DepthPC1"]["Gamma_obs"] > 0, "GPT-2 DepthPC1 syntax sign flip")

    g2bin = qw["gpt2_binary_check"]
    require(g2bin["PRETRAINED_GPT2_RealText"]["DepthPC1_K3"]["KL5_p_one_sided"] <= 0.005, "GPT-2 wikitext DepthPC1 sig")
    require(g2bin["PRETRAINED_GPT2_RealText"]["MidCorePC1_K3"]["KL5_p_one_sided"] <= 0.005, "GPT-2 wikitext MidCore sig")
    for pname, r in g2bin["UNTRAINED_GPT2_RealText"].items():
        require(r["KL5_p_one_sided"] > 0.30 and r["Gamma_p_two_sided"] > 0.10, f"GPT-2 wikitext untrained {pname} null")

    # 5. Astra 62 exact IPF bridge
    a62 = records["astra62_ipf_bridge.json"]
    require(a62["max_pair_diff"] < 1e-15, "Astra62 matched 10 pairs")
    require(abs(a62["laws"]["Matched_Irreducible_5Way_B"]["Omega_P"]) < 1e-14, "Astra62 Omega=0")
    require(a62["laws"]["Matched_Irreducible_5Way_B"]["KL4_irreducible_5way"] > 1e-8, "Astra62 KL4 > 0")
    require(a62["laws"]["Matched_Irreducible_5Way_B"]["thm5_residual"] < 1e-14, "Astra62 Thm5 exact")

    # 6. C. elegans structural orientation control
    worm = records["worm.json"]
    require(0.65 < worm["worm"]["upper_p"] < 0.72, "C. elegans Cook L/R orientation null ~0.6836")

    check_position_controls(records["llm_copula_pt_decisive.json"])
    check_replication(records["llm_3rd_arch_smollm2_copula_pt.json"])
    check_eeg_fits(records["eegmmidb_n100_exact_ipf_certified.json"],
                   records["ds004504_n88_exact_ipf_certified.json"],
                   records["astra63_duality_cert_eeg_cohorts.json"])
    check_articles(records["llm_28k_fable_confound8.json"])
    check_articles(records["llm_v101_clean_dedup.json"], res.parent / "receipts/ordered_row_hashes_28230.txt")
    print(f"OK: {len(records)}/20 empirical JSON receipts verified "
          "(257 participants, 3 LLM architectures, C. elegans and the binary bridge).")

if __name__ == "__main__":
    main()
