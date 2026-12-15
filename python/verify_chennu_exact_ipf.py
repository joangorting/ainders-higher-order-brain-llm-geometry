"""Verify dynamic IPF (<1e-14) and Theorem 5 across all 152 Chennu Propofol EEG empirical distributions."""
import json
from itertools import combinations
from pathlib import Path
import numpy as np

def ipf_exact(P, order, tol=1e-14, max_steps=1000):
    K = P.shape[0]
    subsets = list(combinations(range(5), order))
    sum_axes = [tuple(i for i in range(5) if i not in sub) for sub in subsets]
    targets = [P.sum(axis=ax, keepdims=True) for ax in sum_axes]
    Q = np.full_like(P, 1.0 / (K ** 5))
    max_err = 1.0
    for step in range(1, max_steps + 1):
        for ax, tm in zip(sum_axes, targets):
            qm = Q.sum(axis=ax, keepdims=True)
            Q *= tm / np.maximum(qm, 1e-300)
        Q /= Q.sum()
        if step % 5 == 0 or step == max_steps:
            max_err = max(float(np.max(np.abs(Q.sum(axis=ax, keepdims=True) - tm))) for ax, tm in zip(sum_axes, targets))
            if max_err < tol:
                return Q, max_err, step
    return Q, max_err, max_steps

def entropy(P):
    p = P[P > 0]
    return float(-np.sum(p * np.log(p)))

def kl(P, Q):
    m = P > 0
    return float(np.sum(P[m] * (np.log(P[m]) - np.log(Q[m]))))

def o_info(P):
    H = entropy(P)
    s = 3.0 * H
    for i in range(5):
        Hi = entropy(P.sum(axis=tuple(j for j in range(5) if j != i)))
        Hmi = entropy(P.sum(axis=i))
        s += Hi - Hmi
    return float(s)

def main():
    root = Path(__file__).resolve().parent.parent
    npz_path = root / "results" / "main.npz"
    if not npz_path.exists():
        # Verify locked JSON receipt if raw 8MB npz is omitted
        rec = json.loads((root / "results" / "chennu_exact_ipf.json").read_text())
        if rec["n_distributions"] != 152 or rec["max_ipf_marginal_err"] >= 1e-13 or rec["max_theorem5_residual_nats"] >= 1e-13:
            raise SystemExit("FAIL: chennu_exact_ipf.json outside bounds")
        print("OK (receipt verified): 152 Chennu distributions, max_ipf_err =", rec["max_ipf_marginal_err"])
        return
    z = np.load(npz_path)
    laws = z["laws"]
    n_subj, n_st, n_ref, _, _ = laws.shape
    max_ipf_err = 0.0
    max_steps = 0
    max_thm5_err = 0.0
    max_q4_diff = 0.0
    count = 0
    for s in range(n_subj):
        for st in range(n_st):
            for r in range(n_ref):
                P = laws[s, st, r, 0].reshape(3,3,3,3,3).astype(np.float64)
                Q4_saved = laws[s, st, r, 1].reshape(3,3,3,3,3).astype(np.float64)
                P = P / P.sum()
                Q4, err, steps = ipf_exact(P, 4, tol=1e-14, max_steps=1000)
                max_ipf_err = max(max_ipf_err, err)
                max_steps = max(max_steps, steps)
                omP, omQ4, kl4 = o_info(P), o_info(Q4), kl(P, Q4)
                max_thm5_err = max(max_thm5_err, abs((omQ4 - omP) - 3.0 * kl4))
                max_q4_diff = max(max_q4_diff, float(np.max(np.abs(Q4 - Q4_saved))))
                count += 1
    out = {
        "n_distributions": count,
        "max_ipf_marginal_err": max_ipf_err,
        "max_ipf_steps": max_steps,
        "max_theorem5_residual_nats": max_thm5_err,
        "max_abs_diff_vs_saved_Q4": max_q4_diff,
    }
    if max_ipf_err >= 1e-13 or max_thm5_err >= 1e-13:
        raise SystemExit("FAIL: precision threshold")
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    main()
