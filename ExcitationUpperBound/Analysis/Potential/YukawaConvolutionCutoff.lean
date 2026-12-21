import ExcitationUpperBound.Analysis.Potential.YukawaConvolutionDerivative
import ExcitationUpperBound.Analysis.CompactTestMultipliers
import ExcitationUpperBound.Analysis.ScaledCompactTests

/-! Quantitative compact cutoff errors for the actual Yukawa and directional
Yukawa convolutions of a smooth exponentially bounded source. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff Convolution
namespace Spatial.Analysis

def yukawaSourceCutoff (F : Spatial.EuclideanSpace3 → ℂ) (hF : ContDiff ℝ ∞ F)
    (R : ℝ) (hR : 0 < R) : CompactSchwartzTest :=
  CompactSchwartzTest.mulSmooth F hF (compactScaledCutoff R hR)

private lemma exponentialSource_bounded {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    {F : Spatial.EuclideanSpace3 → ℂ} (hdec : ∀ x, ‖F x‖ ≤ C * Real.exp (-a * ‖x‖)) :
    ∀ x, ‖F x‖ ≤ C := by
  intro x
  have he : Real.exp (-a * ‖x‖) ≤ 1 := by
    simpa only [Real.exp_zero] using
      (Real.exp_le_exp.mpr (show -a * ‖x‖ ≤ 0 by nlinarith [norm_nonneg x]))
  exact (hdec x).trans ((mul_le_mul_of_nonneg_left he hC).trans_eq (mul_one C))

lemma yukawaSourceCutoff_norm_le {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (F : Spatial.EuclideanSpace3 → ℂ) (hF : ContDiff ℝ ∞ F)
    (hdec : ∀ x, ‖F x‖ ≤ C * Real.exp (-a * ‖x‖))
    (R : ℝ) (hR : 0 < R) (x : Spatial.EuclideanSpace3) :
    ‖(yukawaSourceCutoff F hF R hR).val x‖ ≤ C := by
  change ‖F x * (spatialCutoff R x : ℂ)‖ ≤ C
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (spatialCutoff_nonneg R x)]
  exact ((mul_le_mul_of_nonneg_left (spatialCutoff_le_one R x) (norm_nonneg (F x))).trans_eq
    (mul_one _)).trans (exponentialSource_bounded ha hC hdec x)

/-- The same exponent gives a uniform source cutoff error. -/
lemma yukawaSourceCutoff_error {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (F : Spatial.EuclideanSpace3 → ℂ) (hF : ContDiff ℝ ∞ F)
    (hdec : ∀ x, ‖F x‖ ≤ C * Real.exp (-a * ‖x‖))
    (R : ℝ) (hR : 0 < R) (x : Spatial.EuclideanSpace3) :
    ‖(yukawaSourceCutoff F hF R hR).val x - F x‖ ≤ C * Real.exp (-a * R) := by
  change ‖F x * (spatialCutoff R x : ℂ) - F x‖ ≤ _
  by_cases hx : ‖x‖ ≤ R
  · rw [spatialCutoff_eq_one hR hx]
    simp only [Complex.ofReal_one, mul_one, sub_self, norm_zero]
    positivity
  · have heq : F x * (spatialCutoff R x : ℂ) - F x =
        (spatialCutoff R x - 1 : ℝ) • F x := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [heq, norm_smul, Real.norm_eq_abs]
    have hχ : |spatialCutoff R x - 1| ≤ 1 := abs_le.mpr ⟨by
      linarith [spatialCutoff_nonneg R x], by linarith [spatialCutoff_le_one R x]⟩
    have he : Real.exp (-a * ‖x‖) ≤ Real.exp (-a * R) :=
      Real.exp_le_exp.mpr (by nlinarith [lt_of_not_ge hx])
    exact ((mul_le_mul_of_nonneg_right hχ (norm_nonneg (F x))).trans_eq (one_mul _)).trans
      ((hdec x).trans (mul_le_mul_of_nonneg_left he hC))

private lemma kernel_convolution_sub_le (K : Spatial.EuclideanSpace3 → ℝ)
    (hK : Integrable K volume) (F G : Spatial.EuclideanSpace3 → ℂ)
    (hF : Continuous F) (hG : Continuous G) (C δ : ℝ)
    (hFb : ∀ x, ‖F x‖ ≤ C) (hGb : ∀ x, ‖G x‖ ≤ C)
    (hδ : ∀ x, ‖G x - F x‖ ≤ δ) (x : Spatial.EuclideanSpace3) :
    ‖(∫ y, K y • G (x - y)) - ∫ y, K y • F (x - y)‖ ≤ δ * ∫ y, ‖K y‖ := by
  have hFi : Integrable (fun y => K y • F (x - y)) (volume : Measure Spatial.EuclideanSpace3) := by
    have hcont : Continuous (fun y : Spatial.EuclideanSpace3 => F (x - y)) :=
      hF.comp (continuous_const.sub continuous_id)
    simpa only [Pi.smul_def'] using hK.smul_bdd C
      hcont.aestronglyMeasurable
      (Eventually.of_forall (fun y => hFb (x - y)))
  have hGi : Integrable (fun y => K y • G (x - y)) (volume : Measure Spatial.EuclideanSpace3) := by
    have hcont : Continuous (fun y : Spatial.EuclideanSpace3 => G (x - y)) :=
      hG.comp (continuous_const.sub continuous_id)
    simpa only [Pi.smul_def'] using hK.smul_bdd C
      hcont.aestronglyMeasurable
      (Eventually.of_forall (fun y => hGb (x - y)))
  rw [← integral_sub hGi hFi, ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (hGi.sub hFi).norm (hK.norm.const_mul δ)
  intro y
  change ‖K y • G (x - y) - K y • F (x - y)‖ ≤ δ * ‖K y‖
  rw [← smul_sub, norm_smul]
  exact (mul_le_mul_of_nonneg_left (hδ (x - y)) (norm_nonneg (K y))).trans_eq (mul_comm _ _)

lemma yukawaConvolution_kernel_first (μ : ℝ) (F : Spatial.EuclideanSpace3 → ℂ)
    (x : Spatial.EuclideanSpace3) :
    yukawaConvolution μ F x = ∫ y, yukawaKernel μ y • F (x - y) := by
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  have he := convolution_eq_swap (L := L) (μ := (volume : Measure Spatial.EuclideanSpace3))
    (f := yukawaKernel μ) (g := F) (x := x)
  change (∫ y, yukawaKernel μ y • F (x - y)) = ∫ y, yukawaKernel μ (x - y) • F y at he
  rw [he]
  unfold yukawaConvolution
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by
    change (yukawaKernel μ (x - y) : ℂ) * F y = yukawaKernel μ (x - y) • F y
    rw [Complex.real_smul])

/-- Both the functions and their actual directional-kernel convolutions
have uniform cutoff errors tending to zero with this explicit exponential. -/
theorem yukawaSourceCutoff_convolution_errors {μ a C : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hC : 0 ≤ C)
    (F : Spatial.EuclideanSpace3 → ℂ) (hF : ContDiff ℝ ∞ F)
    (hdec : ∀ x, ‖F x‖ ≤ C * Real.exp (-a * ‖x‖)) (R : ℝ) (hR : 0 < R) :
    (∀ x, ‖yukawaConvolution μ (yukawaSourceCutoff F hF R hR).val x -
        yukawaConvolution μ F x‖ ≤
      (C * Real.exp (-a * R)) * ∫ y, ‖yukawaKernel μ y‖) ∧
    (∀ (j : Fin 3) x, ‖yukawaDirectionalConvolution μ j (yukawaSourceCutoff F hF R hR).val x -
        yukawaDirectionalConvolution μ j F x‖ ≤
      (C * Real.exp (-a * R)) * ∫ y, ‖fderiv ℝ (yukawaKernel μ) y (momentumAxis j)‖) := by
  have hb := exponentialSource_bounded ha hC hdec
  have hg := yukawaSourceCutoff_norm_le ha hC F hF hdec R hR
  have herr := yukawaSourceCutoff_error ha hC F hF hdec R hR
  constructor
  · intro x
    rw [yukawaConvolution_kernel_first, yukawaConvolution_kernel_first]
    exact kernel_convolution_sub_le (yukawaKernel μ) (yukawaKernel_integrable hμ)
      F (yukawaSourceCutoff F hF R hR).val hF.continuous
      (yukawaSourceCutoff F hF R hR).val.continuous C _ hb hg herr x
  · intro j x
    exact kernel_convolution_sub_le _ (integrable_yukawaKernel_directional hμ (momentumAxis j))
      F (yukawaSourceCutoff F hF R hR).val hF.continuous
      (yukawaSourceCutoff F hF R hR).val.continuous C _ hb hg herr x

end Spatial.Analysis
