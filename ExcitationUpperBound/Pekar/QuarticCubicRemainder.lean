import ExcitationUpperBound.Pekar.QuarticHigherDegreeBound
import ExcitationUpperBound.Pekar.QuarticScalarRemainder

/-! The exact blueprint numerical C_R and cubic remainder on the
original normalized H¹ tangent chart, with no unspecified constants. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

def pekarQuarticCR : ℝ := pekarQuarticC0 + 3 * pekarQuarticCQ

lemma pekarQuarticCR_pos : 0 < pekarQuarticCR := by
  have h₀ := pekarQuarticC0_nonneg
  have hQ := pekarQuarticCQ_pos
  unfold pekarQuarticCR
  linarith

/-- The literal prescribed coefficient, with T=‖∇ψ‖². -/
lemma pekarQuarticCR_eq_explicit :
    pekarQuarticCR = 2 * Real.sqrt (sobolevGradientNorm pekarCenteredMinimizer ^ 2) +
      2 * pekarQuarticS0 * pekarDensityMapConstant + 1 + pekarDensityMapConstant ^ 2 +
      |pekarMassEnergy 1| + 3 * pekarQuarticCQ := by
  rw [Real.sqrt_sq (show 0 ≤ sobolevGradientNorm pekarCenteredMinimizer from Real.sqrt_nonneg _)]
  rfl

theorem pekarQuartic_normalized_exact (z : SobolevWeakSpace 1)
    (ho : ⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
      z.val (SobolevMultiIndex.zero 1)⟫_ℝ = 0) :
    pekarElectronEnergy (pekarNormalizedTangent pekarCenteredMinimizer z 1) - pekarMassEnergy 1 =
      (pekarQuarticQ z + pekarQuarticHigherTerms z) /
        (1 + ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2) ^ 2 := by
  have he := pekar_normalized_energy_exact_quartic pekarCenteredMinimizer z
    pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy ho
  have hn : pekarQuarticQ z + pekarQuarticHigherTerms z =
      pekarElectronVariationQuadratic pekarCenteredMinimizer z -
        3 * pekarMassEnergy 1 * ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2 +
        2 * ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2 *
          sobolevGradientInnerReal pekarCenteredMinimizer z -
        4 * ⟪sobolevCrossDensityField pekarCenteredMinimizer z, pekarDensityField z⟫_ℝ +
        ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2 * sobolevGradientNorm z ^ 2 -
        ‖pekarDensityField z‖ ^ 2 -
        pekarMassEnergy 1 * ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 4 := by
    rw [pekarQuarticQ_eq_constrained]
    unfold pekarQuarticHigherTerms pekarQuarticLinearField
    rw [real_inner_smul_left]
    ring
  rw [hn]
  exact he

/-- The precise cubic bound with the specified C_R, valid on the
entire unit H¹ tangent ball. -/
theorem pekarQuartic_cubic_remainder (z : SobolevWeakSpace 1)
    (ho : ⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
      z.val (SobolevMultiIndex.zero 1)⟫_ℝ = 0)
    (hz : ‖z‖ ≤ 1) :
    |pekarElectronEnergy (pekarNormalizedTangent pekarCenteredMinimizer z 1) -
      pekarMassEnergy 1 - pekarQuarticQ z| ≤ pekarQuarticCR * ‖z‖ ^ 3 := by
  rw [pekarQuartic_normalized_exact z ho]
  exact pekar_quartic_scalar_remainder
    (‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2) ‖z‖ (pekarQuarticQ z)
    (pekarQuarticHigherTerms z) pekarQuarticC0 pekarQuarticCQ
    (sq_nonneg _) (norm_nonneg _) hz (pekar_quartic_mass_sq_le z)
    pekarQuarticC0_nonneg pekarQuarticCQ_pos.le (pekarQuarticQ_abs_le z)
    (pekarQuarticHigherTerms_abs_le z hz)

theorem pekarQuartic_cubic_remainder_complex_tangent (z : SobolevWeakSpace 1)
    (ho : ⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
      z.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0)
    (hz : ‖z‖ ≤ 1) :
    |pekarElectronEnergy (pekarNormalizedTangent pekarCenteredMinimizer z 1) -
      pekarMassEnergy 1 - pekarQuarticQ z| ≤ pekarQuarticCR * ‖z‖ ^ 3 := by
  have hr := norm_add_sq_real (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))
    (z.val (SobolevMultiIndex.zero 1))
  have hc := norm_add_sq (𝕜 := ℂ) (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))
    (z.val (SobolevMultiIndex.zero 1))
  change ‖pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1) + z.val (SobolevMultiIndex.zero 1)‖ ^ 2 =
    ‖pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)‖ ^ 2 +
      2 * (⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
        z.val (SobolevMultiIndex.zero 1)⟫_ℂ).re + ‖z.val (SobolevMultiIndex.zero 1)‖ ^ 2 at hc
  rw [ho] at hc
  have hreal : ⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
      z.val (SobolevMultiIndex.zero 1)⟫_ℝ = 0 := by
    norm_num at hc
    linarith
  exact pekarQuartic_cubic_remainder z hreal hz

/-- In particular the actual constrained quadratic form is nonnegative
on real tangent vectors (and on the full real-orthogonal complex tangent). -/
theorem pekarQuarticQ_nonneg (z : SobolevWeakSpace 1)
    (ho : ⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
      z.val (SobolevMultiIndex.zero 1)⟫_ℝ = 0) : 0 ≤ pekarQuarticQ z := by
  rw [pekarQuarticQ_eq_constrained]
  exact pekar_minimizer_constrained_quadratic_nonneg pekarCenteredMinimizer z
    pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy ho

end Spatial.Analysis
