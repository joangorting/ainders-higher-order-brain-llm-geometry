"""Fixed-topology permutation and sample statistics for the White comparison."""
import math


def weight_shuffle_fixed_topology(edges, rng):
    ws = [w for (_, _, w) in edges]
    rng.shuffle(ws)
    return [(u, v, w) for (u, v, _), w in zip(edges, ws)]


def summarize(vals):
    mu = sum(vals) / len(vals)
    sd = math.sqrt(sum((x - mu) ** 2 for x in vals) / max(len(vals) - 1, 1))
    return mu, sd
