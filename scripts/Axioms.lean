import DtwLean
/-! Run with `lake env lean scripts/Axioms.lean`. Every main theorem must depend only on
`propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`). -/
#print axioms DTW.isLeast_dtw
#print axioms DTW.dtw_eq_dtwSpec
#print axioms DTW.dtwSpec_succ_succ
