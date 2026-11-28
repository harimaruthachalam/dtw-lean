import DtwLean.Fast
/-! Prints `dtwFast` for deterministic pseudo-random integer sequences.
Run: `lake env lean scripts/CrossCheck.lean`, compare with `python3 scripts/crosscheck.py`. -/
open DTW

/-- Linear congruential generator, values in `[-50, 50]`. -/
def lcg (seed len : ℕ) : List ℤ :=
  (List.range len).map fun k => ((((seed + 1) * 1103515245 + 12345 * (k + 1)) * (k + 7)) % 101 : ℕ) - 50

def caseResult (s m n : ℕ) : ℤ :=
  dtwFast (absCostZ (lcg s (m + 1)) (lcg (s + 1000) (n + 1))) m n

#eval (List.range 20).map fun s => caseResult s (5 + s % 7) (3 + (s * 3) % 11)
#eval caseResult 42 999 999
