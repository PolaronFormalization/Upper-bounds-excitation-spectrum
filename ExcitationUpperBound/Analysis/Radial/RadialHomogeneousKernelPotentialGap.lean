import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelDilationPotential

/-! The denominator in the radial rank-one elimination is genuinely
positive for the same actual normalized Q, by the proved physical radial
potential comparison and the exact unit normalization. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

lemma pekarUnitChoquardPotential_zero_gt_one : 1 < (pekarUnitChoquardPotential 0).re := by
  let μ : ℝ := -3 * pekarMassEnergy 1
  have hμ : 0 < μ := by dsimp only [μ]; linarith [pekarMassEnergy_one_neg]
  have hraw := pekarRadialPotentialProfile_zero_gt_mu pekarCenteredRealMinimizer
    pekarCenteredRealMinimizer_mass pekarCenteredMinimizer_energy pekarCenteredRealMinimizer_nonneg_ae
  change μ < (pekarCoulombPotential pekarCenteredMinimizer
    ((0 : ℝ) • momentumAxis 2 + pekarMinimizerBarycenter pekarCenteredRealMinimizer)).re at hraw
  simp only [zero_smul, pekarCenteredRealMinimizer_barycenter, add_zero] at hraw
  have hconst : (-3 * (pekarMassEnergy 1 : ℂ))⁻¹ = ((μ⁻¹ : ℝ) : ℂ) := by
    dsimp only [μ]
    push_cast
    <;> rfl
  have he := pekarUnitChoquardPotential_eq (0 : Spatial.EuclideanSpace3)
  rw [hconst] at he
  have hr := congrArg Complex.re he
  simp only [smul_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
  rw [hr]
  have hh := mul_lt_mul_of_pos_left hraw (inv_pos.mpr hμ)
  simpa only [inv_mul_cancel₀ hμ.ne'] using hh

end Spatial.Analysis
