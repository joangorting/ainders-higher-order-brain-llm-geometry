"""White graph construction and randomization routines used by the paired comparison."""
import csv
import heapq
import math
import os
from collections import defaultdict
from pathlib import Path

DATA_CSV = Path(os.environ.get(
    "WHITE_CSV", Path(__file__).resolve().parent / "data" / "celegans_white1986.csv"
))


def load_celegans(mode="all"):
    weights = defaultdict(int)
    with DATA_CSV.open("r", encoding="utf-8") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            u, v, kind, syn = row["pre"].strip(), row["post"].strip(), row["type"].strip(), int(row["synapses"])
            if u == v or syn <= 0:
                continue
            if mode != "all" and kind != mode:
                continue
            a, b = (u, v) if u < v else (v, u)
            weights[(a, b)] += syn
    adj = defaultdict(dict)
    for (u, v), w in weights.items():
        adj[u][v] = w
        adj[v][u] = w
    # Giant connected component
    seen = set()
    best_comp = []
    for node in adj:
        if node in seen:
            continue
        comp = []
        stack = [node]
        seen.add(node)
        while stack:
            cur = stack.pop()
            comp.append(cur)
            for nb in adj[cur]:
                if nb not in seen:
                    seen.add(nb)
                    stack.append(nb)
        if len(comp) > len(best_comp):
            best_comp = comp
    best_comp.sort()
    idx = {u: i for i, u in enumerate(best_comp)}
    n = len(best_comp)
    edges = []
    for (u, v), w in sorted(weights.items()):
        if u in idx and v in idx:
            edges.append((idx[u], idx[v], w))
    return n, edges


def all_pairs_shortest_paths(n, edges, weighted=True):
    adj = [[] for _ in range(n)]
    for u, v, w in edges:
        length = 1.0 / math.log1p(w) if weighted else 1.0
        adj[u].append((v, length))
        adj[v].append((u, length))
    dist = []
    for s in range(n):
        d = [math.inf] * n
        d[s] = 0.0
        pq = [(0.0, s)]
        while pq:
            du, u = heapq.heappop(pq)
            if du > d[u]:
                continue
            for v, l in adj[u]:
                nd = du + l
                if nd < d[v]:
                    d[v] = nd
                    heapq.heappush(pq, (nd, v))
        dist.append(d)
    return dist


def maslov_sneppen_rewire(n, edges, rng, swaps_per_edge=8):
    """Degree-preserving (and weight-multiset-preserving) Maslov-Sneppen rewiring."""
    edge_list = [[u, v, w] for (u, v, w) in edges]
    edge_set = {(min(u, v), max(u, v)) for (u, v, _) in edges}
    m = len(edge_list)
    for _ in range(m * swaps_per_edge):
        i = rng.randrange(m)
        j = rng.randrange(m)
        if i == j:
            continue
        u, v, wu = edge_list[i]
        x, y, wx = edge_list[j]
        if rng.random() < 0.5:
            x, y = y, x
        if u == y or x == v or u == x or v == y:
            continue
        e1 = (min(u, y), max(u, y))
        e2 = (min(x, v), max(x, v))
        if e1 in edge_set or e2 in edge_set:
            continue
        old1 = (min(u, v), max(u, v))
        old2 = (min(x, y), max(x, y))
        edge_set.remove(old1)
        edge_set.remove(old2)
        edge_set.add(e1)
        edge_set.add(e2)
        edge_list[i] = [e1[0], e1[1], wu]
        edge_list[j] = [e2[0], e2[1], wx]
    return [tuple(e) for e in edge_list]
