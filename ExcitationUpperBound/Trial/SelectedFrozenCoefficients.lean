import ExcitationUpperBound.Trial.SelectedNumberLocalization
import ExcitationUpperBound.Trial.EnergyCoefficientBounds
import ExcitationUpperBound.Fock.FieldSmearingTranslation

/-! The two nonvanishing frozen coefficients of the physical product energy:
the original number energy and the translation-vacuum zero-point scalar. -/

noncomputable section
set_option maxHeartbeats 500000

namespace Spatial

open Analysis Bosons
open scoped InnerProductSpace BigOperators

private theorem complex_re_product_error (s z : ℂ) (t : ℝ) :
    |(s*z).re-t*s.re|≤‖s‖*‖z-(t:ℂ)‖ := by
  have he : (s*(z-(t:ℂ))).re=(s*z).re-t*s.re := by
    simp only [mul_sub,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    ring
  rw [← he,← norm_mul]
  exact Complex.abs_re_le_norm _

namespace Analysis.PekarCutoffTrialSelection

variable {n : ℕ} {L ε η : ℝ} (a : PekarCutoffTrialSelection n L ε η)

theorem numberAction_pairing (v : Fin (n+1) → ℂ) :
    ⟪numberDomainNumber (a.numberTrialMap v),a.physicalVector v⟫_ℂ=
      ((‖numberHalfMap (a.trialMap v)‖^2 : ℝ):ℂ) := by
  have h := numberGraph_form_pairing (a.numberTrialMap v) (a.trialMap v)
  have he : numberGraphFormInclusion (a.numberTrialMap v)=a.trialMap v :=
    finiteSqueezedNumberTrialMap_form a.basis a.weight a.weight_lt_one a.occupation v
  rw [he,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow] at h
  exact h.symm

theorem numberAction_local_gaussian_error (v : Fin (n+1) → ℂ) {α : ℝ} (hα : 0<α)
    (P y : Spatial.EuclideanSpace3) (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α)
    (hy : ‖y‖≤pekarTranslationVacuumRadius) :
    ‖⟪numberDomainNumber (a.numberTrialMap v),Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)
        (a.physicalVector v)⟫_ℂ-
      (Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2):ℂ)*
        ((‖numberHalfMap (a.trialMap v)‖^2 : ℝ):ℂ)‖≤
    (2*numberDampingHalfConstant (pekarTrialNumberDamping n))*
      finiteSqueezedTrialNumberHalfConstant pekarTrialSqueezingGap pekarResponseTraceBound
        (pekarTrialParticleBound n)*pekarLocalWeylErrorPolynomial α y*
        Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)*‖a.physicalVector v‖^2 := by
  obtain ⟨u,hu,hvac,hunorm⟩ := a.numberAction_exists_form v
  have h := pekarRelativeWeyl_local_gaussian_error a.basis a.basis_derivative_orthogonal
    u (a.trialMap v) hvac (a.trialMap_vacuum v) hα P y hP hy
  rw [hu] at h
  change ‖⟪numberDomainNumber (a.numberTrialMap v),Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)
      (a.physicalVector v)⟫_ℂ-
    (Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2):ℂ)*
      ⟪numberDomainNumber (a.numberTrialMap v),a.physicalVector v⟫_ℂ‖≤_ at h
  rw [a.numberAction_pairing] at h
  apply h.trans
  have hQ : 0≤pekarLocalWeylErrorPolynomial α y := pekarLocalWeylErrorPolynomial_nonneg hα.le y
  have hN := mul_le_mul_of_nonneg_left (a.numberAction_norm v)
    (mul_nonneg hQ (Real.exp_pos (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)).le)
  have hh := mul_le_mul hN (a.trialMap_numberHalf_norm_le v) (norm_nonneg (a.trialMap v))
    (by positivity [numberDampingHalfConstant_nonneg (pekarTrialNumberDamping n)])
  exact hh.trans_eq (by ring)

theorem vacuumField_pairing (v : Fin (n+1) → ℂ) {α : ℝ} (hα : 0<α)
    (P y : Spatial.EuclideanSpace3) :
    α⁻¹*(⟪ordinaryFieldHalfMap
      (pekarComplexTranslationProjection (pekarContractedField y)+
        Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y)) (a.trialMap v),
      Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) (a.physicalVector v)⟫_ℂ).re =
    (pekarTranslationEnergyScalar α P y*
      ⟪a.physicalVector v,Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) (a.physicalVector v)⟫_ℂ).re := by
  have hadd (f g : Spatial.Bosons.OneBoson) : ordinaryFieldHalfMap (f+g) (a.trialMap v)=
      ordinaryFieldHalfMap f (a.trialMap v)+ordinaryFieldHalfMap g (a.trialMap v) := by
    simpa only [ordinaryFieldSmearingMap_apply] using (ordinaryFieldSmearingMap (a.trialMap v)).map_add f g
  have hreal := pekarTranslationField_left_weyl_pairing a.basis a.basis_derivative_orthogonal
      (a.trialMap v) (a.trialMap v) (a.trialMap_vacuum v) (a.trialMap_vacuum v) α P y
  have himag := pekarImaginaryField_left_weyl_pairing a.basis a.basis_derivative_orthogonal
      (a.trialMap v) (a.trialMap v) (a.trialMap_vacuum v) (a.trialMap_vacuum v) α P y
  change ⟪ordinaryFieldHalfMap _ (a.trialMap v),Spatial.Bosons.weylUnitary _ (a.physicalVector v)⟫_ℂ=
    (α:ℂ)*pekarTranslationFieldWeylScalar α P y*
      ⟪a.physicalVector v,Spatial.Bosons.weylUnitary _ (a.physicalVector v)⟫_ℂ at hreal
  change ⟪ordinaryFieldHalfMap _ (a.trialMap v),Spatial.Bosons.weylUnitary _ (a.physicalVector v)⟫_ℂ=
    (α:ℂ)*pekarImaginaryFieldWeylScalar α P y*
      ⟪a.physicalVector v,Spatial.Bosons.weylUnitary _ (a.physicalVector v)⟫_ℂ at himag
  rw [hadd,inner_add_left,hreal,himag]
  change α⁻¹*((α:ℂ)*pekarTranslationFieldWeylScalar α P y*_+
    (α:ℂ)*pekarImaginaryFieldWeylScalar α P y*_).re=_
  rw [show (α:ℂ)*pekarTranslationFieldWeylScalar α P y*
        ⟪a.physicalVector v,Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) (a.physicalVector v)⟫_ℂ+
      (α:ℂ)*pekarImaginaryFieldWeylScalar α P y*
        ⟪a.physicalVector v,Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) (a.physicalVector v)⟫_ℂ =
      (α:ℂ)*(pekarTranslationEnergyScalar α P y*
        ⟪a.physicalVector v,Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) (a.physicalVector v)⟫_ℂ) by
    unfold pekarTranslationEnergyScalar; ring]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  field_simp

theorem vacuumField_local_gaussian_error (v : Fin (n+1) → ℂ) {α : ℝ} (hα : 1≤α)
    (P y : Spatial.EuclideanSpace3) (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α)
    (hy : ‖y‖≤pekarTranslationVacuumRadius) :
    |α⁻¹*(⟪ordinaryFieldHalfMap
      (pekarComplexTranslationProjection (pekarContractedField y)+
        Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y)) (a.trialMap v),
      Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) (a.physicalVector v)⟫_ℂ).re +
      pekarGaussianCoefficient*‖y‖^2*Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)*‖a.physicalVector v‖^2|≤
    ((pekarContractedFieldLocalConstant*pekarRelativeFieldLocalConstant*‖y‖^2+
        α⁻¹*pekarRelativeFieldLocalConstant*‖y‖)*
      finiteSqueezedTrialNumberHalfConstant pekarTrialSqueezingGap pekarResponseTraceBound
        (pekarTrialParticleBound n)*pekarLocalWeylErrorPolynomial α y*
        Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)+
      (pekarTranslationVacuumEnergyCubicConstant*‖y‖^3+
        (pekarMomentumTranslationNormConstant^2/(2*α^2))*‖y‖^2)*
        Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2))*‖a.physicalVector v‖^2 := by
  have hα0 := lt_of_lt_of_le zero_lt_one hα
  rw [a.vacuumField_pairing v hα0]
  let S := pekarTranslationEnergyScalar α P y
  let W := ⟪a.physicalVector v,Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) (a.physicalVector v)⟫_ℂ
  let g := Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)
  let N := ‖a.physicalVector v‖^2
  have hW := finiteSqueezedTrialMap_local_gaussian_error a.basis a.basis_derivative_orthogonal
    a.weight a.weight_lt_one a.occupation a.occupation_vacuum v v hα0 P y hP hy
  have hself : ⟪a.physicalVector v,a.physicalVector v⟫_ℂ=(N:ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow]
  change ‖W-(g:ℂ)*⟪a.physicalVector v,a.physicalVector v⟫_ℂ‖≤_ at hW
  rw [hself,← Complex.ofReal_mul] at hW
  have hQ : 0≤pekarLocalWeylErrorPolynomial α y := pekarLocalWeylErrorPolynomial_nonneg hα0.le y
  have hW' : ‖W-((g*N:ℝ):ℂ)‖≤
      finiteSqueezedTrialNumberHalfConstant pekarTrialSqueezingGap pekarResponseTraceBound
        (pekarTrialParticleBound n)*pekarLocalWeylErrorPolynomial α y*
        Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)*N := by
    apply hW.trans
    have h := mul_le_mul_of_nonneg_left (a.trialMap_numberHalf_norm_le v)
      (show 0≤pekarLocalWeylErrorPolynomial α y*
        Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)*‖a.physicalVector v‖ by positivity)
    exact h.trans_eq (by dsimp only [N]; ring)
  have hprod := (complex_re_product_error S W (g*N)).trans
    (mul_le_mul (pekarTranslationEnergyScalar_local_norm hα P y hP
      (hy.trans pekarTranslationVacuumRadius_le_one)) hW' (norm_nonneg _)
      (by positivity [pekarContractedFieldLocalConstant_nonneg,pekarRelativeFieldLocalConstant_nonneg]))
  have hscalar := mul_le_mul_of_nonneg_left (pekarTranslationEnergyScalar_real_remainder hα0 P y hP)
    (show 0≤g*N by dsimp only [g,N]; positivity)
  have ht := abs_add_le ((S*W).re-g*N*S.re) (g*N*(S.re+pekarGaussianCoefficient*‖y‖^2))
  have hsc : |g*N*(S.re+pekarGaussianCoefficient*‖y‖^2)|≤
      g*N*(pekarTranslationVacuumEnergyCubicConstant*‖y‖^3+
        (pekarMomentumTranslationNormConstant^2/(2*α^2))*‖y‖^2) := by
    rw [abs_mul,abs_of_nonneg (show 0≤g*N by dsimp only [g,N]; positivity)]
    exact hscalar
  have he : (S*W).re+pekarGaussianCoefficient*‖y‖^2*g*N=
      ((S*W).re-g*N*S.re)+g*N*(S.re+pekarGaussianCoefficient*‖y‖^2) := by ring
  change |(S*W).re+pekarGaussianCoefficient*‖y‖^2*g*N|≤_
  rw [he]
  exact (ht.trans (add_le_add hprod hsc)).trans_eq (by dsimp only [g,N]; ring)

end Analysis.PekarCutoffTrialSelection

end Spatial
