"""Reference CPU/NumPy-ready kernel for the 5-node pentagram parity gap
and Berg-Nikolaev 4-point CAT(0) curvature excess (Track B).

Zero third-party dependencies (Python 3.9+ stdlib only) for the exact reference & self-tests.
"""
import math
import random
from itertools import permutations


def _cycles(parity):
    # A rotation of five labels is even, as is reversal (two swaps).
    # Starting at zero and choosing the smaller second label fixes both.
    return tuple(
        (0,) + tail
        for tail in permutations(range(1, 5))
        if tail[0] < tail[-1] and
        sum(a > b for i, a in enumerate(tail) for b in tail[i + 1:]) % 2 == parity
    )


EVEN_CYCLES = _cycles(0)
ODD_CYCLES = _cycles(1)

GOLD_RATIO = (2.0 + math.sqrt(5.0)) / 5.0
GOLD_SYNERGY_CAP = (3.0 - math.sqrt(5.0)) / 5.0  # 0.15278640450004207


def cycle_len(d, cyc):
    return sum(d[cyc[i]][cyc[(i + 1) % 5]] for i in range(5))


def pentagram_synergy(d):
    """Return (even_max, odd_max, asym, synergy) for a 5x5 symmetric distance matrix d."""
    emax = max(cycle_len(d, c) for c in EVEN_CYCLES)
    omax = max(cycle_len(d, c) for c in ODD_CYCLES)
    hi = max(emax, omax)
    lo = min(emax, omax)
    asym = abs(emax - omax)
    syn = 0.0 if hi == 0.0 else 1.0 - lo / hi
    return emax, omax, asym, syn


def bn_quad_excess(d):
    """Maximum normalized Berg-Nikolaev 4-point CAT(0) violation over all 15 ordered quads."""
    best = 0.0
    for a in range(5):
        for b in range(5):
            if b == a:
                continue
            for c in range(5):
                if c in (a, b):
                    continue
                for e in range(5):
                    if e in (a, b, c):
                        continue
                    lhs = d[a][c] ** 2 + d[b][e] ** 2
                    rhs = d[a][b] ** 2 + d[b][c] ** 2 + d[c][e] ** 2 + d[e][a] ** 2
                    if rhs > 0:
                        best = max(best, (lhs - rhs) / rhs)
    return best


def random_tree_metric(rng):
    # Random 7-node weighted tree (5 leaves/sampled nodes + 2 possible Steiner nodes)
    n = 7
    adj = [[] for _ in range(n)]
    for v in range(1, n):
        p = rng.randrange(0, v)
        w = rng.uniform(0.1, 5.0)
        adj[p].append((v, w))
        adj[v].append((p, w))
    # All-pairs shortest paths via DFS
    dist = [[0.0] * n for _ in range(n)]
    for s in range(n):
        stack = [(s, -1, 0.0)]
        while stack:
            u, par, du = stack.pop()
            dist[s][u] = du
            for nxt, w in adj[u]:
                if nxt != par:
                    stack.append((nxt, u, du + w))
    nodes = rng.sample(range(n), 5)
    return [[dist[i][j] for j in nodes] for i in nodes]


def self_test():
    rng = random.Random(20261214)

    # 1. Zero false positives on 1,000 random weighted metric trees (with Steiner nodes)
    max_tree_syn = 0.0
    for _ in range(1000):
        _, _, _, syn = pentagram_synergy(random_tree_metric(rng))
        max_tree_syn = max(max_tree_syn, syn)
    if max_tree_syn > 1e-14:
        raise AssertionError(f"Tree false positive: {max_tree_syn}")

    # 2. Exact regular pentagon attainment
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    d_reg = [
        [0.0 if i == j else (1.0 if (i - j) % 5 in (1, 4) else phi) for j in range(5)]
        for i in range(5)
    ]
    _, _, _, syn_reg = pentagram_synergy(d_reg)
    if abs(syn_reg - GOLD_SYNERGY_CAP) > 1e-14:
        raise AssertionError(f"Regular pentagon mismatch: {syn_reg} vs {GOLD_SYNERGY_CAP}")

    # 3. 1,000 random 3D Euclidean clouds obey CAT(0) cap
    max_euc_syn = 0.0
    for _ in range(1000):
        pts = [(rng.gauss(0, 1), rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(5)]
        d = [[math.dist(pts[i], pts[j]) for j in range(5)] for i in range(5)]
        _, _, _, syn = pentagram_synergy(d)
        max_euc_syn = max(max_euc_syn, syn)
    if max_euc_syn > GOLD_SYNERGY_CAP + 1e-12:
        raise AssertionError(f"Euclidean exceeded CAT(0) cap: {max_euc_syn}")

    # 4. Positive-curvature C_5 graph metric exceeds CAT(0) cap (exact 0.20 > 0.1527864)
    d_c5 = [
        [0.0 if i == j else (1.0 if (i - j) % 5 in (1, 4) else 2.0) for j in range(5)]
        for i in range(5)
    ]
    _, _, _, syn_c5 = pentagram_synergy(d_c5)
    ex_c5 = bn_quad_excess(d_c5)
    if abs(syn_c5 - 0.2) > 1e-14 or syn_c5 <= GOLD_SYNERGY_CAP or ex_c5 <= 0:
        raise AssertionError(f"C5 positive curvature control failed: syn={syn_c5}, bn={ex_c5}")

    # 5. All labelings must give the same result, including after an odd swap.
    hexagon = [[(0.0, 1.0, math.sqrt(3), 2.0, math.sqrt(3))[abs(i-j)]
                for i in range(5)] for j in range(5)]
    for base, expected in ((d_c5, 0.2), (hexagon, 1 / (4 + 3 * math.sqrt(3)))):
        for labels in permutations(range(5)):
            relabeled = [[base[i][j] for j in labels] for i in labels]
            if abs(pentagram_synergy(relabeled)[3] - expected) > 1e-14:
                raise AssertionError(f"Parity table failed at {labels}")

    print(f"Trees (1000 random Steiner trees): max pentagramSynergy = {max_tree_syn:.2e} (PASS)")
    print(f"Regular pentagon: pentagramSynergy = {syn_reg:.12f} == (3-sqrt(5))/5 (PASS)")
    print(f"3D Euclidean (1000 clouds): max pentagramSynergy = {max_euc_syn:.12f} <= {GOLD_SYNERGY_CAP:.12f} (PASS)")
    print(f"C_5 graph metric (pos curvature): pentagramSynergy = {syn_c5:.12f} > CAT(0) cap, bnExcess = {ex_c5:.6f} (PASS)")


if __name__ == "__main__":
    self_test()
