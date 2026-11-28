"""Independent Python DTW (|a-b| cost) on the same pseudo-random sequences as CrossCheck.lean.

Run: python3 scripts/crosscheck.py
"""
def lcg(seed, length):
    return [((((seed + 1) * 1103515245 + 12345 * (k + 1)) * (k + 7)) % 101) - 50 for k in range(length)]

def dtw(x, y):
    m, n = len(x), len(y)
    INF = float("inf")
    D = [[INF] * n for _ in range(m)]
    for i in range(m):
        for j in range(n):
            best = 0 if i == 0 and j == 0 else min(
                D[i-1][j-1] if i and j else INF, D[i-1][j] if i else INF, D[i][j-1] if j else INF)
            D[i][j] = best + abs(x[i] - y[j])
    return D[-1][-1]

def case(s, m, n):
    return dtw(lcg(s, m + 1), lcg(s + 1000, n + 1))

print([case(s, 5 + s % 7, 3 + (s * 3) % 11) for s in range(20)])
print(case(42, 999, 999))
