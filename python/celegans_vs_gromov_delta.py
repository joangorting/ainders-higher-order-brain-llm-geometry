"""Compare the pentagram score with normalized Gromov hyperbolicity.

Both statistics use the same 30,000 quintets in each White graph and 5,000
per null graph. See PAPER.md section 9 for sampling and interpretation,
including the structural comparison with Bobyleva et al. (2025).
"""
import math
import random

from celegans_hoi_pilot import all_pairs_shortest_paths, load_celegans, maslov_sneppen_rewire
from celegans_structural_controls import summarize, weight_shuffle_fixed_topology
from pentagram_synergy_kernel import pentagram_synergy

QUADS_OF_5 = (
    (0, 1, 2, 3),
    (0, 1, 2, 4),
    (0, 1, 3, 4),
    (0, 2, 3, 4),
    (1, 2, 3, 4),
)


def gromov_delta_norm_5(d5):
    """Scale-invariant Gromov 4-point delta-hyperbolicity on a 5-point metric:
    max over all 5 quadruples of (S_(1) - S_(2)) / (2 * diam), where S_(1)>=S_(2)>=S_(3)
    are the three opposite-pair sums d_ab+d_ce, d_ac+d_be, d_ae+d_bc."""
    diam = max(d5[i][j] for i in range(5) for j in range(i + 1, 5))
    if diam <= 0.0:
        return 0.0
    best = 0.0
    for a, b, c, e in QUADS_OF_5:
        s1 = d5[a][b] + d5[c][e]
        s2 = d5[a][c] + d5[b][e]
        s3 = d5[a][e] + d5[b][c]
        if s1 < s2:
            s1, s2 = s2, s1
        if s2 < s3:
            s2, s3 = s3, s2
        if s1 < s2:
            s1, s2 = s2, s1
        delta = 0.5 * (s1 - s2)
        if delta > best:
            best = delta
    return best / diam


def sample_both(dist, n, samples, rng):
    p_vals, g_vals = [], []
    for _ in range(samples):
        nodes = rng.sample(range(n), 5)
        d5 = [[dist[a][b] for b in nodes] for a in nodes]
        p_vals.append(pentagram_synergy(d5)[3])
        g_vals.append(gromov_delta_norm_5(d5))
    mp = sum(p_vals) / samples
    mg = sum(g_vals) / samples
    cov = sum((a - mp) * (b - mg) for a, b in zip(p_vals, g_vals))
    vp = sum((a - mp) ** 2 for a in p_vals)
    vg = sum((b - mg) ** 2 for b in g_vals)
    r = cov / math.sqrt(vp * vg) if vp > 0 and vg > 0 else 0.0
    return mp, mg, r


def main():
    rng = random.Random(20261214)
    print("=== C. elegans Head-to-Head: Pentagram 5-Point Tree-Defect vs Gromov 4-Point Delta (50 Null A + 50 Null B) ===")
    for mode in ("all", "chemical", "electrical"):
        n, edges = load_celegans(mode)
        dist = all_pairs_shortest_paths(n, edges, weighted=True)
        mp_r, mg_r, corr_r = sample_both(dist, n, 30000, rng)

        ms_p, ms_g = [], []
        for _ in range(50):
            rew = maslov_sneppen_rewire(n, edges, rng, swaps_per_edge=6)
            dn = all_pairs_shortest_paths(n, rew, weighted=True)
            cnt = [sum(1 for x in row if math.isfinite(x)) for row in dn]
            rt = max(range(n), key=lambda i: cnt[i])
            comp = [i for i in range(n) if math.isfinite(dn[rt][i])]
            sub = [[dn[a][b] for b in comp] for a in comp]
            mp_n, mg_n, _ = sample_both(sub, len(comp), 5000, rng)
            ms_p.append(mp_n)
            ms_g.append(mg_n)

        ws_p, ws_g = [], []
        for _ in range(50):
            shuf = weight_shuffle_fixed_topology(edges, rng)
            ds = all_pairs_shortest_paths(n, shuf, weighted=True)
            mp_s, mg_s, _ = sample_both(ds, n, 5000, rng)
            ws_p.append(mp_s)
            ws_g.append(mg_s)

        m_msp, s_msp = summarize(ms_p)
        m_msg, s_msg = summarize(ms_g)
        m_wsp, s_wsp = summarize(ws_p)
        m_wsg, s_wsg = summarize(ws_g)
        print(f"\n[{mode}] N={n}, E={len(edges)} | 5-tuple Pearson r(PentagramDefect, GromovDelta) = {corr_r:.4f}")
        print(f"  PentagramDefect: Real={mp_r:.5f} | vs MS-null={m_msp:.5f}±{s_msp:.5f} (z={(mp_r-m_msp)/s_msp:+.2f}) | vs WtShuf-null={m_wsp:.5f}±{s_wsp:.5f} (z={(mp_r-m_wsp)/s_wsp:+.2f})")
        print(f"  GromovDeltaNorm: Real={mg_r:.5f} | vs MS-null={m_msg:.5f}±{s_msg:.5f} (z={(mg_r-m_msg)/s_msg:+.2f}) | vs WtShuf-null={m_wsg:.5f}±{s_wsg:.5f} (z={(mg_r-m_wsg)/s_wsg:+.2f})")


if __name__ == "__main__":
    main()
