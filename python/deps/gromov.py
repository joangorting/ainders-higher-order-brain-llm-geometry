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


