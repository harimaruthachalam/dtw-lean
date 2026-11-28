import DtwLean
/-! Run with `lake env lean scripts/Axioms.lean`. Every main theorem must depend only on
`propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`). -/
#print axioms DTW.isLeast_dtw
#print axioms DTW.dtw_eq_dtwSpec
#print axioms DTW.dtwSpec_succ_succ
#print axioms DTW.dtw_nonneg
#print axioms DTW.dtw_comm
#print axioms DTW.dtw_self
#print axioms DTW.not_triangle_abs
#print axioms DTW.not_triangle_sq
#print axioms DTW.isLeast_table
#print axioms DTW.dtwRegion_le_of_path
#print axioms DTW.exists_path_of_dtwRegion_ne_top
#print axioms DTW.dtw_le_dtwBand
#print axioms DTW.dtwBand_antitone
#print axioms DTW.dtwBand_eq_dtw
#print axioms DTW.dtwBand_ne_top_iff
#print axioms DTW.IsWarpingPath.exists_mem_row
#print axioms DTW.IsWarpingPath.exists_mem_col
#print axioms DTW.lbKimFL_le_dtw
#print axioms DTW.lbKim_le_dtw
#print axioms DTW.lbKim_le_dtw_sq
#print axioms DTW.IsWarpingPath.nodup
#print axioms DTW.lbKeogh_le_dtwBand
#print axioms DTW.lbKeogh_le_dtwBand_sq
#print axioms DTW.step_iff
#print axioms DTW.IsWarpingPath.length_le
#print axioms DTW.exists_isWarpingPath_length_eq
#print axioms DTW.exists_isWarpingPath_length_eq_max
#print axioms DTW.dtwFast_eq_table
#print axioms DTW.dtwFast_localCost
#print axioms DTW.lbKeoghRegion_le_dtwRegion
#print axioms DTW.lbYi_le_dtw
