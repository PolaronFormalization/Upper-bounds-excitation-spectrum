import ExcitationUpperBound.Pekar.QuarticDenominator

/-! The exact first and mixed-degree estimates in the prescribed cubic
remainder, on the original H¹ and Riesz carriers. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace Spatial.Analysis

private local instance : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩

lemma pekar_quartic_gradient_inner_abs_le (u z : SobolevWeakSpace 1) :
    |sobolevGradientInnerReal u z| ≤ sobolevGradientNorm u * ‖z‖ := by
  rw [sobolevGradientInnerReal_eq_gradientCLM]
  calc
    |(⟪sobolevGradientCLM u, sobolevGradientCLM z⟫_ℂ).re| ≤
        ‖⟪sobolevGradientCLM u, sobolevGradientCLM z⟫_ℂ‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ‖sobolevGradientCLM u‖ * ‖sobolevGradientCLM z‖ :=
      norm_inner_le_norm (𝕜 := ℂ) _ _
    _ = sobolevGradientNorm u * sobolevGradientNorm z := by
      rw [sobolevGradientCLM_norm, sobolevGradientCLM_norm]
    _ ≤ sobolevGradientNorm u * ‖z‖ :=
      mul_le_mul_of_nonneg_left (by
        nlinarith [pekar_quartic_gradient_sq_le z, norm_nonneg z,
          show 0 ≤ sobolevGradientNorm z by unfold sobolevGradientNorm; positivity])
        (by unfold sobolevGradientNorm; positivity)

lemma pekar_quartic_cross_norm_le (u z : SobolevWeakSpace 1) :
    ‖sobolevCrossDensityField u z‖ ≤
      (4 / Real.sqrt 3) * ‖sobolevToLpThree u‖ * ‖z‖ := by
  have hzero : ‖z.val (SobolevMultiIndex.zero 1)‖ ≤ ‖z‖ := by
    nlinarith [pekar_quartic_mass_sq_le z, norm_nonneg z,
      norm_nonneg (z.val (SobolevMultiIndex.zero 1))]
  calc
    _ ≤ (4 / Real.sqrt 3) * ‖sobolevToLpThree u‖ *
        ‖z.val (SobolevMultiIndex.zero 1)‖ :=
      sobolevCrossDensityField_norm_le_three_two u z
    _ ≤ (4 / Real.sqrt 3) * ‖sobolevToLpThree u‖ * ‖z‖ :=
      mul_le_mul_of_nonneg_left hzero
        (mul_nonneg (by positivity) (norm_nonneg (sobolevToLpThree u)))

end Spatial.Analysis
