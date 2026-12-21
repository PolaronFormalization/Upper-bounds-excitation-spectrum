import ExcitationUpperBound.Energy.Cross.CrossFieldIdentification
import ExcitationUpperBound.Trial.Translation.TranslationVacuumEnergy
import ExcitationUpperBound.Fock.Weyl.VacuumFieldWeylPairing

/-! Exact physical field–Weyl coefficients in the translation vacuum. -/

noncomputable section

namespace Spatial

open Analysis Bosons
open scoped InnerProductSpace BigOperators

theorem ordinaryFieldHalf_pairing (f : Spatial.Bosons.OneBoson) (u v : PhononNumberFormGraph) :
    ⟪ordinaryFieldHalfMap f u,numberDomainEmbedding (1/2) (by norm_num) v⟫_ℂ =
      ⟪numberDomainEmbedding (1/2) (by norm_num) u,ordinaryFieldHalfMap f v⟫_ℂ :=
  Spatial.Bosons.ordinaryField_symmetric f (ordinaryFieldHalfInput f u) (ordinaryFieldHalfInput f v)

/-- Exact left-action field pairing, with the original Weyl unitary. -/
theorem vacuumDirection_field_left_weyl_pairing (f w : Spatial.Bosons.OneBoson)
    (u v : PhononNumberFormGraph)
    (hu : ordinaryAnnihilationHalfMap f u = 0)
    (hv : ordinaryAnnihilationHalfMap f v = 0) :
    ⟪ordinaryFieldHalfMap f u,Spatial.Bosons.weylUnitary w (numberDomainEmbedding (1/2) (by norm_num) v)⟫_ℂ =
      ⟪f,w⟫_ℂ * ⟪numberDomainEmbedding (1/2) (by norm_num) u,
        Spatial.Bosons.weylUnitary w (numberDomainEmbedding (1/2) (by norm_num) v)⟫_ℂ := by
  have he : numberDomainEmbedding (1/2) (by norm_num)
      (weylWeightedMap (1/2) (by norm_num) (by norm_num) w v) =
      Spatial.Bosons.weylUnitary w (numberDomainEmbedding (1/2) (by norm_num) v) :=
    weylWeightedInput_embedding (1/2) (by norm_num) (by norm_num) w v
  rw [← he, ordinaryFieldHalf_pairing, vacuumDirection_field_weyl_pairing f w u v hu hv, he]

/-- The actual relative-field scalar before taking its real part. -/
def pekarTranslationFieldWeylScalar (α : ℝ) (P y : Spatial.EuclideanSpace3) : ℂ :=
  ⟪pekarComplexTranslationProjection (pekarContractedField y),pekarRelativeField α P y⟫_ℂ

/-- The momentum correction contributes only to the imaginary part of this
real-field scalar; its real part is precisely the zero-point coefficient. -/
theorem pekarTranslationFieldWeylScalar_re (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    (pekarTranslationFieldWeylScalar α P y).re = (pekarTranslationVacuumEnergyScalar y).re := by
  have hreal : (⟪pekarComplexTranslationProjection (pekarContractedField y),
      hessianRealFieldInclusion (pekarMomentumTranslationDifference α P y)⟫_ℂ).im = 0 := by
    rw [← pekarContractedRealField_inclusion y,
      pekarComplexTranslationProjection_inclusion, hessianRealFieldInclusion_inner]
    exact Complex.ofReal_im _
  have hpair : ⟪pekarComplexTranslationProjection (pekarContractedField y),
      hessianRealFieldInclusion (pekarRealTranslationDifference y)⟫_ℂ =
      pekarTranslationVacuumEnergyScalar y := by
    unfold pekarTranslationVacuumEnergyScalar
    rw [pekarComplexTranslationProjection_apply (hessianRealFieldInclusion (pekarRealTranslationDifference y)),
      inner_sub_right, pekarComplexProjection_orthogonal, sub_zero]
  rw [pekarTranslationFieldWeylScalar, pekarRelativeField_real_imaginary,
    inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, hreal, sub_zero, sub_zero, hpair]

/-- Exact contraction of the translation component against arbitrary actual
vectors vacuum outside the selected internal modes. -/
theorem pekarTranslationField_left_weyl_pairing {M : ℕ} {K : Type*}
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (hb : ∀ i : Fin M, ∀ j : Fin 3, ⟪b (Sum.inl i),pekarDerivativeField [j]⟫_ℂ = 0)
    (u v : PhononNumberFormGraph) (hu : HasVacuumComplement b u) (hv : HasVacuumComplement b v)
    (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    ⟪ordinaryFieldHalfMap (pekarComplexTranslationProjection (pekarContractedField y)) u,
      Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)
        (numberDomainEmbedding (1/2) (by norm_num) v)⟫_ℂ =
      (α:ℂ)*pekarTranslationFieldWeylScalar α P y*
        ⟪numberDomainEmbedding (1/2) (by norm_num) u,
          Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)
            (numberDomainEmbedding (1/2) (by norm_num) v)⟫_ℂ := by
  have hf : ∀ i : Fin M, ⟪b (Sum.inl i),
      pekarComplexTranslationProjection (pekarContractedField y)⟫_ℂ = 0 := fun i =>
    pekarComplexTranslationProjection_orthogonal_of_derivatives _ _ (hb i)
  rw [vacuumDirection_field_left_weyl_pairing _ _ u v
      (hu.annihilation_eq_zero_of_orthogonal b u _ hf)
      (hv.annihilation_eq_zero_of_orthogonal b v _ hf), inner_smul_right]
  rfl

/-- The imaginary dressing coefficient also belongs exactly to the
translation vacuum directions. -/
theorem pekarImaginaryField_orthogonal_selected {M : ℕ} {K : Type*}
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (hb : ∀ i : Fin M, ∀ j : Fin 3, ⟪b (Sum.inl i),pekarDerivativeField [j]⟫_ℂ = 0)
    (α : ℝ) (P y : Spatial.EuclideanSpace3) (i : Fin M) :
    ⟪b (Sum.inl i),Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y)⟫_ℂ = 0 := by
  have he : hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y) =
      pekarComplexTranslationProjection (hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y)) := by
    rw [pekarComplexTranslationProjection_apply, pekarImaginaryFieldCoefficient_internal_projection, sub_zero]
  rw [inner_smul_right, he,
    pekarComplexTranslationProjection_orthogonal_of_derivatives _ _ (hb i), mul_zero]

theorem pekarImaginaryField_left_weyl_pairing {M : ℕ} {K : Type*}
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (hb : ∀ i : Fin M, ∀ j : Fin 3, ⟪b (Sum.inl i),pekarDerivativeField [j]⟫_ℂ = 0)
    (u v : PhononNumberFormGraph) (hu : HasVacuumComplement b u) (hv : HasVacuumComplement b v)
    (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    ⟪ordinaryFieldHalfMap (Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y)) u,
      Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)
        (numberDomainEmbedding (1/2) (by norm_num) v)⟫_ℂ =
      (α:ℂ)*pekarImaginaryFieldWeylScalar α P y*
        ⟪numberDomainEmbedding (1/2) (by norm_num) u,
          Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)
            (numberDomainEmbedding (1/2) (by norm_num) v)⟫_ℂ := by
  rw [vacuumDirection_field_left_weyl_pairing _ _ u v
      (hu.annihilation_eq_zero_of_orthogonal b u _ (pekarImaginaryField_orthogonal_selected b hb α P y))
      (hv.annihilation_eq_zero_of_orthogonal b v _ (pekarImaginaryField_orthogonal_selected b hb α P y)),
    inner_smul_right, ← pekarImaginaryFieldWeylScalar_unprojected]

end Spatial
