import ExcitationUpperBound.Trial.ContractedFieldTranslation
import ExcitationUpperBound.Trial.VacuumFieldMatrixElements

/-! Uniform physical coefficient bounds in the parabolic momentum ball. -/

noncomputable section

namespace Spatial

open Analysis Bosons
open scoped InnerProductSpace

theorem pekarMomentumCorrection_physical_norm {α : ℝ} (hα : 0<α)
    (P : Spatial.EuclideanSpace3) (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α) :
    ‖pekarMomentumCorrection α P‖≤α⁻¹ := by
  have hsq : ‖pekarMomentumCorrection α P‖^2≤(α⁻¹)^2 := by
    rw [pekarMomentumCorrection_norm_sq α hα.ne']
    calc
      _ ≤ (Real.sqrt (2*landauPekarMass)*α)^2/(2*α^4*landauPekarMass) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hP 2) (by positivity [landauPekarMass_pos])
      _ = _ := by
        rw [mul_pow,Real.sq_sqrt (by positivity [landauPekarMass_pos])]
        field_simp [landauPekarMass_pos.ne']
  exact (sq_le_sq₀ (norm_nonneg _) (inv_nonneg.mpr hα.le)).mp hsq

def pekarRelativeFieldLocalConstant : ℝ :=
  pekarDerivativeNormSum 1 []+pekarMomentumTranslationNormConstant

theorem pekarRelativeFieldLocalConstant_nonneg : 0≤pekarRelativeFieldLocalConstant :=
  add_nonneg (pekarDerivativeNormSum_nonneg _ _) pekarMomentumTranslationNormConstant_nonneg

theorem pekarRelativeField_physical_norm {α : ℝ} (hα : 1≤α)
    (P y : Spatial.EuclideanSpace3) (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α) :
    ‖pekarRelativeField α P y‖≤pekarRelativeFieldLocalConstant*‖y‖ := by
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  rw [pekarRelativeField_real_imaginary]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Complex.norm_I,one_mul]
  have hreal := pekarRealTranslationDifference_norm_le y
  simp only [norm_hessianRealFieldInclusion] at hreal ⊢
  apply (add_le_add hreal
    (pekarMomentumTranslationDifference_physical_norm hα0 P y hP)).trans
  have hd : pekarMomentumTranslationNormConstant/α≤pekarMomentumTranslationNormConstant := by
    exact (div_le_iff₀ hα0).mpr (by nlinarith [pekarMomentumTranslationNormConstant_nonneg])
  have hm := mul_le_mul_of_nonneg_right hd (norm_nonneg y)
  unfold pekarRelativeFieldLocalConstant
  nlinarith

theorem pekarImaginaryFieldCoefficient_physical_norm {α : ℝ} (hα : 0<α)
    (P y : Spatial.EuclideanSpace3) (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α) :
    ‖Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y)‖≤α⁻¹ := by
  rw [norm_smul,Complex.norm_I,one_mul,norm_hessianRealFieldInclusion,
    pekarImaginaryFieldCoefficient,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (pekarElectronAutocorrelation_re_nonneg y)]
  exact (mul_le_mul (pekarElectronAutocorrelation_re_le_one y)
    (pekarMomentumCorrection_physical_norm hα P hP) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem pekarImaginaryFieldCoefficient_translation_norm {α : ℝ} (hα : 0<α)
    (P y : Spatial.EuclideanSpace3) (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α) :
    ‖oneBosonTranslation y (Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y))-
      Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y)‖ ≤
      (pekarMomentumTranslationNormConstant/α)*‖y‖ := by
  have he : oneBosonTranslation y
        (Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y))-
      Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y) =
      Complex.I • ((pekarElectronAutocorrelation y).re •
        hessianRealFieldInclusion (pekarMomentumTranslationDifference α P y)) := by
    change lpTranslation 2 y (Complex.I • hessianRealFieldInclusion
      ((-(pekarElectronAutocorrelation y).re) • pekarMomentumCorrection α P))-
      Complex.I • hessianRealFieldInclusion
        ((-(pekarElectronAutocorrelation y).re) • pekarMomentumCorrection α P) = _
    rw [map_smul, map_smul, lpTranslation_real_smul, ← realFieldInclusion_translation]
    simp only [pekarMomentumTranslationDifference,map_sub]
    module
  rw [he,norm_smul,Complex.norm_I,one_mul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (pekarElectronAutocorrelation_re_nonneg y),norm_hessianRealFieldInclusion]
  exact (mul_le_mul (pekarElectronAutocorrelation_re_le_one y)
    (pekarMomentumTranslationDifference_physical_norm hα P y hP) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem pekarTranslationFieldWeylScalar_local_norm {α : ℝ} (hα : 1≤α)
    (P y : Spatial.EuclideanSpace3) (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α) (hy : ‖y‖≤1) :
    ‖pekarTranslationFieldWeylScalar α P y‖≤
      (pekarContractedFieldLocalConstant*pekarRelativeFieldLocalConstant)*‖y‖^2 := by
  apply (norm_inner_le_norm _ _).trans
  exact (mul_le_mul
    ((pekarComplexTranslationProjection_norm_le _).trans (pekarContractedField_local_norm y hy))
    (pekarRelativeField_physical_norm hα P y hP) (norm_nonneg _)
      (mul_nonneg pekarContractedFieldLocalConstant_nonneg (norm_nonneg _))).trans_eq (by ring)

theorem pekarImaginaryFieldWeylScalar_local_norm {α : ℝ} (hα : 1≤α)
    (P y : Spatial.EuclideanSpace3) (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α) :
    ‖pekarImaginaryFieldWeylScalar α P y‖≤
      α⁻¹*pekarRelativeFieldLocalConstant*‖y‖ := by
  rw [pekarImaginaryFieldWeylScalar_unprojected]
  apply (norm_inner_le_norm _ _).trans
  exact (mul_le_mul (pekarImaginaryFieldCoefficient_physical_norm (lt_of_lt_of_le zero_lt_one hα) P y hP)
    (pekarRelativeField_physical_norm hα P y hP) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- The complete translation-vacuum scalar, including the imaginary dressing. -/
def pekarTranslationEnergyScalar (α : ℝ) (P y : Spatial.EuclideanSpace3) : ℂ :=
  pekarTranslationFieldWeylScalar α P y+pekarImaginaryFieldWeylScalar α P y

theorem pekarTranslationEnergyScalar_local_norm {α : ℝ} (hα : 1≤α)
    (P y : Spatial.EuclideanSpace3) (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α) (hy : ‖y‖≤1) :
    ‖pekarTranslationEnergyScalar α P y‖≤
      pekarContractedFieldLocalConstant*pekarRelativeFieldLocalConstant*‖y‖^2+
        α⁻¹*pekarRelativeFieldLocalConstant*‖y‖ :=
  (norm_add_le _ _).trans (add_le_add
    (pekarTranslationFieldWeylScalar_local_norm hα P y hP hy)
    (pekarImaginaryFieldWeylScalar_local_norm hα P y hP))

theorem pekarTranslationEnergyScalar_real_remainder {α : ℝ} (hα : 0<α)
    (P y : Spatial.EuclideanSpace3) (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α) :
    |(pekarTranslationEnergyScalar α P y).re+pekarGaussianCoefficient*‖y‖^2|≤
      pekarTranslationVacuumEnergyCubicConstant*‖y‖^3+
        (pekarMomentumTranslationNormConstant^2/(2*α^2))*‖y‖^2 := by
  have hs : |(pekarTranslationFieldWeylScalar α P y).re+pekarGaussianCoefficient*‖y‖^2|≤
      pekarTranslationVacuumEnergyCubicConstant*‖y‖^3 := by
    rw [pekarTranslationFieldWeylScalar_re]
    have h := (Complex.abs_re_le_norm (pekarTranslationVacuumEnergyScalar y+
      ((pekarGaussianCoefficient*‖y‖^2 : ℝ):ℂ))).trans (pekarTranslationVacuumEnergyScalar_cubic y)
    simpa only [Complex.add_re,Complex.ofReal_re] using h
  have hi : |(pekarImaginaryFieldWeylScalar α P y).re|≤
      (pekarMomentumTranslationNormConstant^2/(2*α^2))*‖y‖^2 := by
    rw [abs_of_nonneg (pekarImaginaryFieldWeylScalar_re_nonneg α P y)]
    exact pekarImaginaryFieldWeylScalar_re_bound hα P y hP
  unfold pekarTranslationEnergyScalar
  rw [Complex.add_re]
  calc
    _ = |((pekarTranslationFieldWeylScalar α P y).re+pekarGaussianCoefficient*‖y‖^2)+
        (pekarImaginaryFieldWeylScalar α P y).re| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hs hi)

end Spatial
