"""Bridge Astra 62 exact matched positive laws directly to the Q4 IPF & Pentagram detector."""
import json, math
from pathlib import Path
from itertools import combinations, product
import numpy as np

def ipf_exact(P, order, tol=1e-14, max_steps=5000):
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
    p = 1.0 / 256.0
    lam = 0.170527734625  # root where Omega(B_lam) = 0 to ~1e-16
    I = np.zeros((2,2,2,2,2), dtype=np.float64)
    S = np.zeros((2,2,2,2,2), dtype=np.float64)
    for x in product(range(2), repeat=5):
        w = sum(x)
        I[x] = (p ** w) * ((1.0 - p) ** (5 - w))
        if w == 0:
            S[x] = (1.0 - p) * (1.0 - 4.0 * p)
        elif w == 1:
            S[x] = p * (1.0 - p)
        elif w == 5:
            S[x] = p * p
    B = (1.0 - lam) * I + lam * S

    # Verify identical 10 pairwise marginals
    max_pair_diff = 0.0
    for i, j in combinations(range(5), 2):
        ax = tuple(m for m in range(5) if m not in (i, j))
        max_pair_diff = max(max_pair_diff, float(np.max(np.abs(I.sum(axis=ax) - B.sum(axis=ax)))))

    # Exact IPF Q2, Q3, Q4 on both I and B
    out = {"max_pair_diff": max_pair_diff, "laws": {}}
    vals = np.array([-1.0, 1.0], dtype=np.float64)
    parity = np.einsum("a,b,c,d,e->abcde", vals, vals, vals, vals, vals)

    for label, P in [("Pairwise_Ind_I", I), ("Matched_Irreducible_5Way_B", B)]:
        Q2, e2, s2 = ipf_exact(P, 2)
        Q3, e3, s3 = ipf_exact(P, 3)
        Q4, e4, s4 = ipf_exact(P, 4)
        kl2, kl3, kl4 = kl(P, Q2), kl(P, Q3), kl(P, Q4)
        omP, omQ2, omQ4 = o_info(P), o_info(Q2), o_info(Q4)
        thm5_err = abs((omQ4 - omP) - 3.0 * kl4)
        gam_P = float(np.sum(P * parity))
        gam_Q4 = float(np.sum(Q4 * parity))
        gam_diff = gam_P - gam_Q4
        # Exact parity log-odds contrast
        even_prod = float(np.sum(np.log(P[parity > 0])))
        odd_prod = float(np.sum(np.log(P[parity < 0])))
        out["laws"][label] = {
            "Omega_P": omP, "Omega_Q2": omQ2, "Omega_Q4": omQ4,
            "KL2": kl2, "KL3": kl3, "KL4_irreducible_5way": kl4,
            "thm5_residual": thm5_err,
            "Gamma_diff": gam_diff,
            "log_interaction_contrast": odd_prod - even_prod,
            "ipf_err_Q4": e4, "ipf_steps_Q4": s4,
            "min_cell_prob": float(np.min(P)),
        }
        print(f"{label:28s}: Om(P)={omP:+.2e} | KL2={kl2:.6e} KL4={kl4:.6e} | thm5_err={thm5_err:.2e} | Gam_diff={gam_diff:+.6e} | ipf_err={e4:.2e} ({s4} steps)")

    print(f"Max 10-pair marginal diff between I and B: {max_pair_diff:.2e}")
    with open(str(Path(__file__).resolve().parent.parent / "results" / "astra62_ipf_bridge.json"), "w") as f:
        json.dump(out, f, indent=2)

if __name__ == "__main__":
    main()
