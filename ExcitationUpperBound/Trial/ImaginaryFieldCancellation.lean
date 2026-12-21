import ExcitationUpperBound.Trial.Electron.ElectronAutocorrelation
import ExcitationUpperBound.Trial.Translation.TranslationProjection

/-!
# Exact real cancellation of the imaginary momentum dressing

The scalar uses the actual electron overlap, ordinary translation
projection, momentum correction and physical relative field. The real
part is a squared translation difference, gaining the additional power
required in the uncorrected energy estimate.
-/

noncomputable section

namespace Spatial

open Analysis MeasureTheory Bosons
open scoped InnerProductSpace BigOperators

theorem pekarElectronAutocorrelation_im (y : Spatial.EuclideanSpace3) :
    (pekarElectronAutocorrelation y).im = 0 := by
  have hi : (∫ x, (⟪pekarCenteredRepresentative x, pekarCenteredRepresentative (x+y)⟫_ℂ).im) =
      (pekarElectronAutocorrelation y).im := by
    simpa only [RCLike.im_eq_complex_im, pekarElectronAutocorrelation] using
      integral_im (pekarElectronAutocorrelation_integrand_integrable y)
  rw [← hi]
  simp only [RCLike.inner_apply', Complex.star_def, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, pekarCenteredRepresentative_im, neg_zero,
    mul_zero, zero_mul, add_zero, integral_zero]

theorem pekarElectronAutocorrelation_re_nonneg (y : Spatial.EuclideanSpace3) :
    0 ≤ (pekarElectronAutocorrelation y).re := by
  have hi : (∫ x, (⟪pekarCenteredRepresentative x, pekarCenteredRepresentative (x+y)⟫_ℂ).re) =
      (pekarElectronAutocorrelation y).re := by
    simpa only [RCLike.re_eq_complex_re, pekarElectronAutocorrelation] using
      integral_re (pekarElectronAutocorrelation_integrand_integrable y)
  rw [← hi]
  apply integral_nonneg
  intro x
  simp only [RCLike.inner_apply', Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    pekarCenteredRepresentative_im, neg_zero, mul_zero, sub_zero]
  exact mul_nonneg (pekarCenteredRepresentative_pos _).le (pekarCenteredRepresentative_pos _).le

theorem pekarElectronAutocorrelation_re_le_one (y : Spatial.EuclideanSpace3) :
    (pekarElectronAutocorrelation y).re ≤ 1 :=
  (Complex.re_le_norm _).trans (pekarElectronAutocorrelation_norm_le y)

theorem pekarMomentumCorrection_internal_projection (α : ℝ) (P : Spatial.EuclideanSpace3) :
    pekarComplexInternalProjection (hessianRealFieldInclusion (pekarMomentumCorrection α P)) = 0 := by
  have hj (j : Fin 3) : pekarComplexInternalProjection
      (hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j])) = 0 :=
    pekarComplexInternalProjection_derivative j
  simp only [pekarMomentumCorrection, map_smul, map_sum,
    pekarComplexInternalProjection.map_smul_of_tower, hj, smul_zero, Finset.sum_const_zero]

/-- The real coefficient of the momentum field π(j), with its physical minus sign. -/
def pekarImaginaryFieldCoefficient (α : ℝ) (P y : Spatial.EuclideanSpace3) : RealOnePhonon :=
  (-(pekarElectronAutocorrelation y).re) • pekarMomentumCorrection α P

theorem pekarImaginaryFieldCoefficient_internal_projection (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    pekarComplexInternalProjection
      (hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y)) = 0 := by
  rw [pekarImaginaryFieldCoefficient, map_smul,
    pekarComplexInternalProjection.map_smul_of_tower,
    pekarMomentumCorrection_internal_projection, smul_zero]

/-- Literal zero-mode Weyl scalar from the imaginary dressing field. -/
def pekarImaginaryFieldWeylScalar (α : ℝ) (P y : Spatial.EuclideanSpace3) : ℂ :=
  ⟪Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y),
    pekarComplexTranslationProjection (pekarRelativeField α P y)⟫_ℂ

theorem pekarImaginaryFieldWeylScalar_unprojected (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    pekarImaginaryFieldWeylScalar α P y =
      ⟪Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y),
        pekarRelativeField α P y⟫_ℂ := by
  have hz : pekarComplexInternalProjection
      (Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y)) = 0 := by
    rw [map_smul, pekarImaginaryFieldCoefficient_internal_projection, smul_zero]
  have hi := pekarComplexInternalProjection_isPositive.isSymmetric
    (Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y)) (pekarRelativeField α P y)
  change ⟪pekarComplexInternalProjection _, _⟫_ℂ = ⟪_, pekarComplexInternalProjection _⟫_ℂ at hi
  rw [hz, inner_zero_left] at hi
  rw [pekarImaginaryFieldWeylScalar, pekarComplexTranslationProjection_apply, inner_sub_right, ← hi, sub_zero]

/-- Translation isometry supplies the exact factor one half. -/
theorem pekarMomentumCorrection_translation_defect_pairing (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    ⟪pekarMomentumCorrection α P, pekarMomentumTranslationDifference α P y⟫_ℝ =
      ‖pekarMomentumTranslationDifference α P y‖ ^ 2 / 2 := by
  rw [pekarMomentumTranslationDifference, inner_sub_right, real_inner_self_eq_norm_sq,
    norm_sub_sq_real, LinearIsometry.norm_map]
  ring

/-- Exact cancellation; this holds before any momentum-range estimate. -/
theorem pekarImaginaryFieldWeylScalar_re (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    (pekarImaginaryFieldWeylScalar α P y).re =
      (pekarElectronAutocorrelation y).re / 2 *
        ‖pekarMomentumTranslationDifference α P y‖ ^ 2 := by
  rw [pekarImaginaryFieldWeylScalar_unprojected, pekarRelativeField_real_imaginary,
    inner_smul_left, inner_sub_right, inner_smul_right,
    hessianRealFieldInclusion_inner, hessianRealFieldInclusion_inner]
  simp only [Complex.mul_re, Complex.sub_re, Complex.mul_im, Complex.sub_im,
    Complex.conj_I, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, zero_sub,
    one_mul, neg_mul, neg_neg, add_zero]
  rw [pekarImaginaryFieldCoefficient, real_inner_smul_left,
    pekarMomentumCorrection_translation_defect_pairing]
  ring

theorem pekarImaginaryFieldWeylScalar_re_nonneg (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    0 ≤ (pekarImaginaryFieldWeylScalar α P y).re := by
  rw [pekarImaginaryFieldWeylScalar_re]
  exact mul_nonneg (div_nonneg (pekarElectronAutocorrelation_re_nonneg y) (by norm_num)) (sq_nonneg _)

/-- The actual scalar is O(α⁻²|y|²) in real part throughout the physical momentum ball. -/
theorem pekarImaginaryFieldWeylScalar_re_bound {α : ℝ} (hα : 0 < α)
    (P y : Spatial.EuclideanSpace3) (hP : ‖P‖ ≤ Real.sqrt (2*landauPekarMass)*α) :
    (pekarImaginaryFieldWeylScalar α P y).re ≤
      (pekarMomentumTranslationNormConstant ^ 2 / (2 * α ^ 2)) * ‖y‖ ^ 2 := by
  rw [pekarImaginaryFieldWeylScalar_re]
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (pekarMomentumTranslationDifference_physical_norm hα P y hP) 2
  calc
    _ ≤ (1/2 : ℝ) * ‖pekarMomentumTranslationDifference α P y‖^2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pekarElectronAutocorrelation_re_le_one y) (by norm_num))
        (sq_nonneg _)
    _ ≤ (1/2 : ℝ) * (pekarMomentumTranslationNormConstant / α * ‖y‖)^2 :=
      mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = _ := by ring

end Spatial
