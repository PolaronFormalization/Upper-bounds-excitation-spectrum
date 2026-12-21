import ExcitationUpperBound.Pekar.QuarticEnergyNumerator
import ExcitationUpperBound.Pekar.EulerEquation

/-! Euler cancellation in the exact normalized Pekar quartic numerator. -/
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma onePhonon_real_inner_eq_re (f g : Spatial.OnePhonon) :
    ⟪f, g⟫_ℝ = (⟪f, g⟫_ℂ).re := by
  rw [L2.inner_def, L2.inner_def]
  change (∫ x, ⟪f x, g x⟫_ℝ) =
    RCLike.re (∫ x, ⟪f x, g x⟫_ℂ)
  rw [← integral_re (L2.integrable_inner f g)]
  apply integral_congr_ae
  filter_upwards [] with x
  exact real_inner_eq_re_inner (𝕜 := ℂ) (f x) (g x)

lemma sobolevGradientInnerReal_eq_gradientCLM (u z : SobolevWeakSpace 1) :
    sobolevGradientInnerReal u z =
      (⟪sobolevGradientCLM u, sobolevGradientCLM z⟫_ℂ).re := by
  simp only [sobolevGradientInnerReal, PiLp.inner_apply,
    sobolevGradientCLM_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact onePhonon_real_inner_eq_re
    (u.val (sobolevFirstIndex j)) (z.val (sobolevFirstIndex j))

/-- The linear gradient-density terms cancel for every complex H¹ tangent
direction with zero original L² inner product. -/
theorem pekar_quartic_linear_cancellation (u z : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (horth : ⟪u.val (SobolevMultiIndex.zero 1), z.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0) :
    2 * sobolevGradientInnerReal u z =
      2 * ⟪pekarDensityField u, (2 : ℝ) • sobolevCrossDensityField u z⟫_ℝ := by
  have h := pekar_minimizer_real_stationarity u hmass henergy z
  rw [← sobolevGradientInnerReal_eq_gradientCLM] at h
  rw [horth] at h
  simp only [Complex.zero_re, mul_zero] at h
  have hreal : ⟪pekarDensityField u, sobolevCrossDensityField u z⟫_ℝ =
      (⟪pekarDensityField u, sobolevCrossDensityField u z⟫_ℂ).re :=
    onePhonon_real_inner_eq_re
      (pekarDensityField u) (sobolevCrossDensityField u z)
  rw [← hreal] at h
  rw [real_inner_smul_right]
  change 2 * sobolevGradientInnerReal u z =
    2 * (2 * ⟪pekarDensityField u, sobolevCrossDensityField u z⟫_ℝ)
  linarith [h]

end Spatial.Analysis
