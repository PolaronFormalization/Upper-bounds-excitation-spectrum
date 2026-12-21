import ExcitationUpperBound.Pekar.Density.DensityMap

/-! The actual density map is locally Lipschitz for the original H¹ metric;
the Pekar electron energy is therefore continuous in that same graph norm. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal
namespace Spatial.Analysis

private lemma density_zeroth_difference_norm_le (u v : SobolevWeakSpace 1) :
    ‖u.val (SobolevMultiIndex.zero 1) - v.val (SobolevMultiIndex.zero 1)‖ ≤ ‖u - v‖ := by
  change ‖(u - v).val (SobolevMultiIndex.zero 1)‖ ≤ ‖u - v‖
  have he := sobolevOrderOne_norm_sq (u - v)
  nlinarith [norm_nonneg (u - v), norm_nonneg ((u - v).val (SobolevMultiIndex.zero 1)),
    sq_nonneg (sobolevGradientNorm (u - v))]

theorem pekarDensityField_sub_norm_le_h1 (u v : SobolevWeakSpace 1) :
    ‖pekarDensityField u - pekarDensityField v‖ ≤
      pekarDensityMapConstant * (‖u‖ + ‖v‖) * ‖u - v‖ :=
  (pekarDensityField_sub_norm_le u v).trans (mul_le_mul_of_nonneg_left
    (density_zeroth_difference_norm_le u v)
    (mul_nonneg pekarDensityMapConstant_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _))))

theorem pekarDensityField_sub_norm_le_h1_of_norm_le {B : ℝ} (u v : SobolevWeakSpace 1)
    (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ‖pekarDensityField u - pekarDensityField v‖ ≤ (2 * pekarDensityMapConstant * B) * ‖u - v‖ := by
  have hB : 0 ≤ B := (norm_nonneg u).trans hu
  exact (pekarDensityField_sub_norm_le_of_norm_le u v hu hv).trans
    (mul_le_mul_of_nonneg_left (density_zeroth_difference_norm_le u v)
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) pekarDensityMapConstant_pos.le) hB))

theorem pekarDensityField_lipschitzOn_closedBall {B : ℝ} (hB : 0 ≤ B) :
    LipschitzOnWith ⟨2 * pekarDensityMapConstant * B,
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) pekarDensityMapConstant_pos.le) hB⟩ pekarDensityField
      (Metric.closedBall (0 : SobolevWeakSpace 1) B) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro u hu v hv
  have hu' : ‖u‖ ≤ B := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
  have hv' : ‖v‖ ≤ B := by simpa only [Metric.mem_closedBall, dist_zero_right] using hv
  rw [dist_eq_norm, dist_eq_norm]
  change ‖pekarDensityField u - pekarDensityField v‖ ≤
    (2 * pekarDensityMapConstant * B) * ‖u - v‖
  exact pekarDensityField_sub_norm_le_h1_of_norm_le u v hu' hv'

theorem continuous_pekarDensityField : Continuous pekarDensityField := by
  apply continuous_iff_seqContinuous.mpr
  intro v u hv
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc : Tendsto (fun n => pekarDensityMapConstant * (‖v n‖ + ‖u‖)) atTop
      (𝓝 (pekarDensityMapConstant * (‖u‖ + ‖u‖))) :=
    tendsto_const_nhds.mul (((continuous_norm.tendsto u).comp hv).add tendsto_const_nhds)
  have he := hc.mul (tendsto_iff_norm_sub_tendsto_zero.mp hv)
  apply squeeze_zero (fun n => norm_nonneg _)
    (fun n => pekarDensityField_sub_norm_le_h1 (v n) u)
  simpa only [mul_zero] using he

theorem continuous_pekarElectronEnergy : Continuous pekarElectronEnergy :=
  (continuous_sobolevGradientNorm.pow 2).sub (continuous_pekarDensityField.norm.pow 2)

end Spatial.Analysis
