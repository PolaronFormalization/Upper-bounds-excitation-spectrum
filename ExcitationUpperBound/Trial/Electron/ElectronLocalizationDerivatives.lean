import ExcitationUpperBound.Trial.Electron.ElectronLocalizationScaling
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Exact scalar derivative identities used in the original-space kinetic IMS calculation. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace Spatial.Analysis

def electronLocalizationProfileDerivative (j : Fin 3) (x : Spatial.EuclideanSpace3) : ℝ :=
  fderiv ℝ electronLocalizationProfile x (momentumAxis j)

lemma electronLocalizationProfileDerivative_continuous (j : Fin 3) :
    Continuous (electronLocalizationProfileDerivative j) := by
  have hs : ContDiff ℝ 1 electronLocalizationProfile := electronLocalizationProfile_contDiff.of_le (by simp)
  exact (hs.continuous_fderiv (by simp)).clm_apply continuous_const

lemma electronLocalizationProfileDerivative_hasCompactSupport (j : Fin 3) :
    HasCompactSupport (electronLocalizationProfileDerivative j) :=
  electronLocalizationProfile_hasCompactSupport.fderiv_apply ℝ (momentumAxis j)

lemma electronLocalizationProfileDerivative_sq_integrable (j : Fin 3) :
    Integrable (fun x => electronLocalizationProfileDerivative j x ^ 2)
      (volume : Measure Spatial.EuclideanSpace3) :=
  ((electronLocalizationProfileDerivative_continuous j).pow 2).integrable_of_hasCompactSupport
    (by
      change HasCompactSupport (fun x => electronLocalizationProfileDerivative j x ^ 2)
      exact (electronLocalizationProfileDerivative_hasCompactSupport j).comp_left
        (g := fun r : ℝ => r ^ 2) (by norm_num))

/-- Source cancellation ∫χ ∂jχ=0, proved by genuine compact integration by parts. -/
theorem electronLocalizationProfile_derivative_cancellation (j : Fin 3) :
    (∫ x, electronLocalizationProfile x * electronLocalizationProfileDerivative j x ∂volume) = 0 := by
  have hχ := electronLocalizationProfile_contDiff.continuous
  have hd := electronLocalizationProfileDerivative_continuous j
  have hi₁ : Integrable (fun x => electronLocalizationProfileDerivative j x * electronLocalizationProfile x) volume :=
    (hd.mul hχ).integrable_of_hasCompactSupport
      ((electronLocalizationProfileDerivative_hasCompactSupport j).mul_right)
  have hi₂ : Integrable (fun x => electronLocalizationProfile x * electronLocalizationProfileDerivative j x) volume :=
    (hχ.mul hd).integrable_of_hasCompactSupport electronLocalizationProfile_hasCompactSupport.mul_right
  have hi₀ : Integrable (fun x => electronLocalizationProfile x * electronLocalizationProfile x) volume :=
    (hχ.mul hχ).integrable_of_hasCompactSupport electronLocalizationProfile_hasCompactSupport.mul_right
  have hs : Differentiable ℝ electronLocalizationProfile := electronLocalizationProfile_contDiff.differentiable (by simp)
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₀
    (fun x _ => hs x) (fun x _ => hs x)
  have hrev : (∫ x, electronLocalizationProfileDerivative j x * electronLocalizationProfile x ∂volume) =
      ∫ x, electronLocalizationProfile x * electronLocalizationProfileDerivative j x ∂volume := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun _ => mul_comm _ _)
  change (∫ x, electronLocalizationProfile x * electronLocalizationProfileDerivative j x ∂volume) =
    -(∫ x, electronLocalizationProfileDerivative j x * electronLocalizationProfile x ∂volume) at hibp
  rw [hrev] at hibp
  linarith

/-- Literal x-derivative of the localization multiplier. -/
def electronLocalizationCoefficientDerivative (L : ℝ) (j : Fin 3)
    (y x : Spatial.EuclideanSpace3) : ℝ :=
  dilationAmplitude L * L⁻¹ * electronLocalizationProfileDerivative j (L⁻¹ • (x - y))

lemma electronLocalizationCoefficient_fderiv (L : ℝ) (j : Fin 3)
    (y x : Spatial.EuclideanSpace3) :
    fderiv ℝ (electronLocalizationCoefficient L y) x (momentumAxis j) =
      electronLocalizationCoefficientDerivative L j y x := by
  have harg : HasFDerivAt (fun z : Spatial.EuclideanSpace3 => L⁻¹ • (z - y))
      (L⁻¹ • ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3) x :=
    ((hasFDerivAt_id x).sub_const y).const_smul L⁻¹
  have hχ := (electronLocalizationProfile_contDiff.differentiable (by simp)
    (L⁻¹ • (x - y))).hasFDerivAt
  have hd := ((hχ.comp x harg).const_mul (dilationAmplitude L)).fderiv
  have he := congrArg (fun T : Spatial.EuclideanSpace3 →L[ℝ] ℝ => T (momentumAxis j)) hd
  change (fderiv ℝ (fun z : Spatial.EuclideanSpace3 =>
    dilationAmplitude L * electronLocalizationProfile (L⁻¹ • (z - y))) x) (momentumAxis j) =
    dilationAmplitude L * L⁻¹ * electronLocalizationProfileDerivative j (L⁻¹ • (x - y))
  simpa only [Function.comp_def, electronLocalizationCoefficientDerivative,
    electronLocalizationProfileDerivative, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul,
    mul_assoc] using he

/-- Exact L⁻² derivative-square normalization in the center variable. -/
theorem electronLocalizationCoefficientDerivative_integral_sq (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    (∫ y, electronLocalizationCoefficientDerivative L j y x ^ 2 ∂volume) =
      L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume := by
  let F : Spatial.EuclideanSpace3 → ℝ := fun z =>
    (dilationAmplitude L * L⁻¹ * electronLocalizationProfileDerivative j (L⁻¹ • z)) ^ 2
  have ht := ((volume : Measure Spatial.EuclideanSpace3).measurePreserving_sub_left x).integral_comp
    (Homeomorph.subLeft x).measurableEmbedding F
  change (∫ y, F (x - y) ∂volume) = _
  rw [ht]
  change (∫ z, (dilationAmplitude L * L⁻¹ * electronLocalizationProfileDerivative j (L⁻¹ • z)) ^ 2 ∂volume) = _
  simp_rw [mul_pow]
  rw [integral_const_mul, scale_integral L⁻¹ (inv_ne_zero hL.ne')
    (fun z => electronLocalizationProfileDerivative j z ^ 2)
    (((electronLocalizationProfileDerivative_continuous j).pow 2).stronglyMeasurable),
    ← inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hL.le 3)]
  calc
    _ = (dilationAmplitude L ^ 2 * L ^ 3) * L⁻¹ ^ 2 *
        (∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) := by ring
    _ = _ := by rw [dilationAmplitude_sq L hL, one_mul]

/-- Exact vanishing of the scaled mixed term in the center variable. -/
theorem electronLocalizationCoefficient_derivative_cancellation (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    (∫ y, electronLocalizationCoefficient L y x *
      electronLocalizationCoefficientDerivative L j y x ∂volume) = 0 := by
  let H : Spatial.EuclideanSpace3 → ℝ := fun z =>
    electronLocalizationProfile z * electronLocalizationProfileDerivative j z
  let F : Spatial.EuclideanSpace3 → ℝ := fun z =>
    (dilationAmplitude L * electronLocalizationProfile (L⁻¹ • z)) *
      (dilationAmplitude L * L⁻¹ * electronLocalizationProfileDerivative j (L⁻¹ • z))
  have ht := ((volume : Measure Spatial.EuclideanSpace3).measurePreserving_sub_left x).integral_comp
    (Homeomorph.subLeft x).measurableEmbedding F
  change (∫ y, F (x - y) ∂volume) = 0
  rw [ht]
  have he : F = fun z => (dilationAmplitude L ^ 2 * L⁻¹) * H (L⁻¹ • z) := by
    funext z
    dsimp only [F, H]
    ring
  rw [he, integral_const_mul, scale_integral L⁻¹ (inv_ne_zero hL.ne') H
    ((electronLocalizationProfile_contDiff.continuous.mul
      (electronLocalizationProfileDerivative_continuous j)).stronglyMeasurable)]
  have hz : (∫ z, H z ∂volume) = 0 := electronLocalizationProfile_derivative_cancellation j
  rw [hz, mul_zero, mul_zero]

end Spatial.Analysis
