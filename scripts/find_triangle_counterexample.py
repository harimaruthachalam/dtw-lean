"""Brute-force search for small integer sequences violating the DTW triangle inequality.

Usage: python3 scripts/find_triangle_counterexample.py
Prints the first equal-length counterexample (lexicographic over values 0..2, length L)
for the cost |a-b| and for (a-b)^2. The Lean file DtwLean/Properties.lean proves the
reported instance; this script only finds it.
"""
import itertools


def dtw(x, y, c):
    m, n = len(x), len(y)
    INF = float("inf")
    D = [[INF] * n for _ in range(m)]
    for i in range(m):
        for j in range(n):
            best = 0 if i == 0 and j == 0 else min(
                D[i - 1][j - 1] if i and j else INF,
                D[i - 1][j] if i else INF,
                D[i][j - 1] if j else INF,
            )
            D[i][j] = best + c(x[i], y[j])
    return D[m - 1][n - 1]


costs = {"abs": lambda a, b: abs(a - b), "sq": lambda a, b: (a - b) ** 2}
for name, c in costs.items():
    for L in range(1, 4):
        seqs = list(itertools.product(range(3), repeat=L))
        found = None
        for x, y, z in itertools.product(seqs, repeat=3):
            gap = dtw(x, z, c) - dtw(x, y, c) - dtw(y, z, c)
            if gap > 0:
                found = (x, y, z, dtw(x, z, c), dtw(x, y, c), dtw(y, z, c))
                break
        print(name, "L=%d" % L, found)
        if found:
            break
