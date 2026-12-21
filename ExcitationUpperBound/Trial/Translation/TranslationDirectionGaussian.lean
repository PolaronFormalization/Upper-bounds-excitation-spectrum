import ExcitationUpperBound.Trial.Translation.TranslationVacuumKernel

/-! Gaussian comparison needs vacuum only in the actual displacement's
translation direction. The other internal modes may be arbitrary. -/

noncomputable section
namespace Spatial
open Analysis Bosons
open scoped InnerProductSpace BigOperators

theorem pekarRelativeWeyl_translation_direction_error (u v : PhononNumberFormGraph)
    {α : ℝ} (hα : 0 < α) (P y : Spatial.EuclideanSpace3)
    (hP : ‖P‖ ≤ Real.sqrt (2 * landauPekarMass) * α)
    (hy : ‖y‖ ≤ pekarTranslationVacuumRadius)
    (hu : ordinaryAnnihilationHalfMap ((α : ℂ) •
      pekarComplexTranslationProjection (pekarRelativeField α P y)) u=0)
    (hv : ordinaryAnnihilationHalfMap ((α : ℂ) •
      pekarComplexTranslationProjection (pekarRelativeField α P y)) v=0) :
    ‖⟪numberDomainEmbedding (1/2) (by norm_num) u,
        Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y)
          (numberDomainEmbedding (1/2) (by norm_num) v)⟫_ℂ -
      (Real.exp (-(α ^ 2 * pekarTranslationVacuumExponent α P y)) : ℂ) *
        ⟪numberDomainEmbedding (1/2) (by norm_num) u,
          numberDomainEmbedding (1/2) (by norm_num) v⟫_ℂ‖ ≤
      2 * Real.exp (-(pekarGaussianCoefficient / 2) * α ^ 2 * ‖y‖ ^ 2) *
        (pekarDerivativeNormSum 2 [] * α * ‖y‖ ^ 2 +
          pekarMomentumTranslationNormConstant * ‖y‖) *
        ‖numberDomainEmbedding (1/2) (by norm_num) u‖ * ‖v‖ := by
  let f := (α : ℂ) • pekarComplexTranslationProjection (pekarRelativeField α P y)
  let g := (α : ℂ) • pekarComplexInternalProjection (pekarRelativeField α P y)
  have h := vacuumMode_weyl_pairing_error f g
    (pekarRelativeDisplacement_projections_orthogonal α P y) u v hu hv
  have he : -‖f‖ ^ 2 / 2 = -(α ^ 2 * pekarTranslationVacuumExponent α P y) := by
    dsimp only [f, pekarTranslationVacuumExponent]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα.le]
    ring
  have hfg : f + g = (α : ℂ) • pekarRelativeField α P y :=
    (pekarRelativeDisplacement_projection_split α P y).symm
  rw [hfg, he] at h
  have hg : ‖g‖ ≤ pekarDerivativeNormSum 2 [] * α * ‖y‖ ^ 2 +
      pekarMomentumTranslationNormConstant * ‖y‖ := by
    dsimp only [g]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα.le]
    apply (mul_le_mul_of_nonneg_left
      (pekarComplexInternalProjection_relative_physical_norm hα P y hP) hα.le).trans_eq
    field_simp
    <;> ring
  have hexp : Real.exp (-(α ^ 2 * pekarTranslationVacuumExponent α P y)) ≤
      Real.exp (-(pekarGaussianCoefficient / 2) * α ^ 2 * ‖y‖ ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left
      (pekarTranslationVacuumExponent_lower α P y hy) (sq_nonneg α)]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num)) hg (norm_nonneg _)
      (by positivity)) (norm_nonneg _)) (norm_nonneg _))

theorem pekarRelativeWeyl_translation_direction_gaussian_error (u v : PhononNumberFormGraph)
    {α : ℝ} (hα : 0 < α) (P y : Spatial.EuclideanSpace3)
    (hP : ‖P‖ ≤ Real.sqrt (2 * landauPekarMass) * α)
    (hy : ‖y‖ ≤ pekarTranslationVacuumRadius)
    (hu : ordinaryAnnihilationHalfMap ((α : ℂ) •
      pekarComplexTranslationProjection (pekarRelativeField α P y)) u=0)
    (hv : ordinaryAnnihilationHalfMap ((α : ℂ) •
      pekarComplexTranslationProjection (pekarRelativeField α P y)) v=0) :
    ‖⟪numberDomainEmbedding (1/2) (by norm_num) u,
        Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y)
          (numberDomainEmbedding (1/2) (by norm_num) v)⟫_ℂ -
      (Real.exp (-pekarGaussianCoefficient * α ^ 2 * ‖y‖ ^ 2) : ℂ) *
        ⟪numberDomainEmbedding (1/2) (by norm_num) u,
          numberDomainEmbedding (1/2) (by norm_num) v⟫_ℂ‖ ≤
      pekarLocalWeylErrorPolynomial α y *
        Real.exp (-(pekarGaussianCoefficient / 2) * α ^ 2 * ‖y‖ ^ 2) *
        ‖numberDomainEmbedding (1/2) (by norm_num) u‖ * ‖v‖ := by
  let U := numberDomainEmbedding (1/2) (by norm_num) u
  let V := numberDomainEmbedding (1/2) (by norm_num) v
  let a := Real.exp (-(α ^ 2 * pekarTranslationVacuumExponent α P y))
  let z := Real.exp (-pekarGaussianCoefficient * α ^ 2 * ‖y‖ ^ 2)
  let E := Real.exp (-(pekarGaussianCoefficient / 2) * α ^ 2 * ‖y‖ ^ 2)
  let R := pekarMomentumTranslationNormConstant ^ 2 / 2 * ‖y‖ ^ 2 +
    α ^ 2 * pekarSqueezedQuarticConstant * ‖y‖ ^ 4
  have hR : 0 ≤ R := by
    dsimp only [R]
    positivity [pekarSqueezedQuarticConstant_nonneg]
  have hi : ‖⟪U, V⟫_ℂ‖ ≤ ‖U‖ * ‖v‖ :=
    (norm_inner_le_norm U V).trans
      (mul_le_mul_of_nonneg_left (numberDomainEmbedding_norm (1/2) (by norm_num) v) (norm_nonneg U))
  have hg : ‖(a : ℂ) * ⟪U, V⟫_ℂ - (z : ℂ) * ⟪U, V⟫_ℂ‖ ≤
      R * E * ‖U‖ * ‖v‖ := by
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (pekarTranslationVacuumGaussian_comparison hα P y hP hy) hi
      (norm_nonneg _) (mul_nonneg hR (Real.exp_pos _).le)).trans_eq (by ring)
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (⟪U, Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y) V⟫_ℂ)
    ((a : ℂ) * ⟪U, V⟫_ℂ) ((z : ℂ) * ⟪U, V⟫_ℂ)
  have hl := pekarRelativeWeyl_translation_direction_error u v hα P y hP hy hu hv
  exact (ht.trans (add_le_add hl hg)).trans_eq (by
    dsimp only [pekarLocalWeylErrorPolynomial, U, R, E]
    ring)


end Spatial
