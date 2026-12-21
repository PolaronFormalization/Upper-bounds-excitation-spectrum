import ExcitationUpperBound.Analysis.Riesz.RieszHeatKernels
noncomputable section
namespace Spatial.Analysis

theorem rieszKernelOne_lower_of_norm_bound (z : Spatial.EuclideanSpace3) (hz : z ≠ 0)
    (D : ℝ) (hD : 0 < D) (hbound : ‖z‖ ≤ D) :
    1/(2*Real.pi^2*D^2) ≤ rieszKernelOne z := by
  have hn := norm_pos_iff.mpr hz
  have hp : 0 < 2*Real.pi^2 := by positivity
  have hs : ‖z‖^2 ≤ D^2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
  apply one_div_le_one_div_of_le (mul_pos hp (sq_pos_of_pos hn))
  exact mul_le_mul_of_nonneg_left hs hp.le

end Spatial.Analysis
