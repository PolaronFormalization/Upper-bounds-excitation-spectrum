import ExcitationUpperBound.Trial.Translation.TranslationProjection
import ExcitationUpperBound.Fock.Weyl.VacuumComplementWeyl
import ExcitationUpperBound.Analysis.Gaussian.GaussianLocalization

/-!
# The local Gaussian of the physical relative Weyl kernel

Vacuum in the three translation modes factors off the exact projected
Gaussian. The internal displacement is estimated using the actual Pekar
Taylor remainder, including the momentum correction.
-/

noncomputable section

namespace Spatial

open Analysis Bosons
open scoped InnerProductSpace BigOperators

theorem pekarComplexInternalProjection_relative_physical_norm
    {α : ℝ} (hα : 0 < α) (P y : Spatial.EuclideanSpace3)
    (hP : ‖P‖ ≤ Real.sqrt (2 * landauPekarMass) * α) :
    ‖pekarComplexInternalProjection (pekarRelativeField α P y)‖ ≤
      pekarDerivativeNormSum 2 [] * ‖y‖ ^ 2 +
        pekarMomentumTranslationNormConstant / α * ‖y‖ := by
  rw [pekarRelativeField_real_imaginary, map_sub, map_smul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Complex.norm_I, one_mul]
  apply add_le_add
  · simpa only [mul_comm] using pekarComplexInternalProjection_real_difference y
  · apply (pekarComplexInternalProjection_norm_apply_le _).trans
    rw [norm_hessianRealFieldInclusion]
    exact pekarMomentumTranslationDifference_physical_norm hα P y hP

/-- A fixed physical neighborhood where the projected translation
Gaussian is uniformly coercive. -/
def pekarTranslationVacuumRadius : ℝ :=
  Classical.choose pekarTranslationVacuumExponent_local_lower

theorem pekarTranslationVacuumRadius_pos : 0 < pekarTranslationVacuumRadius :=
  (Classical.choose_spec pekarTranslationVacuumExponent_local_lower).1

theorem pekarTranslationVacuumRadius_le_one : pekarTranslationVacuumRadius ≤ 1 :=
  (Classical.choose_spec pekarTranslationVacuumExponent_local_lower).2.1

theorem pekarTranslationVacuumExponent_lower (α : ℝ) (P y : Spatial.EuclideanSpace3)
    (hy : ‖y‖ ≤ pekarTranslationVacuumRadius) :
    (pekarGaussianCoefficient / 2) * ‖y‖ ^ 2 ≤ pekarTranslationVacuumExponent α P y :=
  (Classical.choose_spec pekarTranslationVacuumExponent_local_lower).2.2 α P y hy

theorem pekarTranslationVacuumGaussian_comparison
    {α : ℝ} (hα : 0 < α) (P y : Spatial.EuclideanSpace3)
    (hP : ‖P‖ ≤ Real.sqrt (2 * landauPekarMass) * α)
    (hy : ‖y‖ ≤ pekarTranslationVacuumRadius) :
    |Real.exp (-(α ^ 2 * pekarTranslationVacuumExponent α P y)) -
        Real.exp (-pekarGaussianCoefficient * α ^ 2 * ‖y‖ ^ 2)| ≤
      (pekarMomentumTranslationNormConstant ^ 2 / 2 * ‖y‖ ^ 2 +
        α ^ 2 * pekarSqueezedQuarticConstant * ‖y‖ ^ 4) *
          Real.exp (-(pekarGaussianCoefficient / 2) * α ^ 2 * ‖y‖ ^ 2) := by
  have h := gaussian_exponent_difference_bound hα.le (norm_nonneg y)
    (pekarTranslationVacuumExponent_lower α P y hy)
    (show pekarGaussianCoefficient / 2 ≤ pekarGaussianCoefficient by
      linarith [pekarGaussianCoefficient_pos])
    (pekarTranslationVacuumExponent_remainder hα P y hP)
  convert h using 1
  congr 1
  field_simp
  <;> ring

/-- The actual relative displacement has an orthogonal translation/internal split. -/
theorem pekarRelativeDisplacement_projection_split (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    (α : ℂ) • pekarRelativeField α P y =
      (α : ℂ) • pekarComplexTranslationProjection (pekarRelativeField α P y) +
        (α : ℂ) • pekarComplexInternalProjection (pekarRelativeField α P y) := by
  rw [pekarComplexTranslationProjection_apply, smul_sub]
  abel

theorem pekarRelativeDisplacement_projections_orthogonal (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    ⟪(α : ℂ) • pekarComplexTranslationProjection (pekarRelativeField α P y),
      (α : ℂ) • pekarComplexInternalProjection (pekarRelativeField α P y)⟫_ℂ = 0 := by
  rw [inner_smul_left, inner_smul_right, pekarComplexProjection_orthogonal, mul_zero, mul_zero]

/-- Exact local comparison for any vectors vacuum in the complementary
modes of the selected internal basis. -/
theorem pekarRelativeWeyl_translation_vacuum_error {M : ℕ} {K : Type*}
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (hb : ∀ i : Fin M, ∀ j : Fin 3, ⟪b (Sum.inl i), pekarDerivativeField [j]⟫_ℂ = 0)
    (u v : PhononNumberFormGraph) (hu : HasVacuumComplement b u) (hv : HasVacuumComplement b v)
    {α : ℝ} (hα : 0 < α) (P y : Spatial.EuclideanSpace3)
    (hP : ‖P‖ ≤ Real.sqrt (2 * landauPekarMass) * α)
    (hy : ‖y‖ ≤ pekarTranslationVacuumRadius) :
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
  have hf : ∀ i : Fin M, ⟪b (Sum.inl i), f⟫_ℂ = 0 := by
    intro i
    rw [show f = (α : ℂ) • pekarComplexTranslationProjection (pekarRelativeField α P y) from rfl,
      inner_smul_right, pekarComplexTranslationProjection_orthogonal_of_derivatives _ _ (hb i), mul_zero]
  have h := vacuumMode_weyl_pairing_error f g
    (pekarRelativeDisplacement_projections_orthogonal α P y) u v
    (hu.annihilation_eq_zero_of_orthogonal b u f hf)
    (hv.annihilation_eq_zero_of_orthogonal b v f hf)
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

/-- Explicit local error polynomial; every coefficient is a fixed Pekar
quantity, independent of the squeezed mode space. -/
def pekarLocalWeylErrorPolynomial (α : ℝ) (y : Spatial.EuclideanSpace3) : ℝ :=
  2 * (pekarDerivativeNormSum 2 [] * α * ‖y‖ ^ 2 +
    pekarMomentumTranslationNormConstant * ‖y‖) +
  pekarMomentumTranslationNormConstant ^ 2 / 2 * ‖y‖ ^ 2 +
    α ^ 2 * pekarSqueezedQuarticConstant * ‖y‖ ^ 4

/-- The actual relative Weyl matrix coefficient has the mass-normalized
Gaussian as its leading term, uniformly over the selected internal basis. -/
theorem pekarRelativeWeyl_local_gaussian_error {M : ℕ} {K : Type*}
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (hb : ∀ i : Fin M, ∀ j : Fin 3, ⟪b (Sum.inl i), pekarDerivativeField [j]⟫_ℂ = 0)
    (u v : PhononNumberFormGraph) (hu : HasVacuumComplement b u) (hv : HasVacuumComplement b v)
    {α : ℝ} (hα : 0 < α) (P y : Spatial.EuclideanSpace3)
    (hP : ‖P‖ ≤ Real.sqrt (2 * landauPekarMass) * α)
    (hy : ‖y‖ ≤ pekarTranslationVacuumRadius) :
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
  have hl := pekarRelativeWeyl_translation_vacuum_error b hb u v hu hv hα P y hP hy
  exact (ht.trans (add_le_add hl hg)).trans_eq (by
    dsimp only [pekarLocalWeylErrorPolynomial, U, R, E]
    ring)

/-- Specialization to the entire actual finite squeezed occupation space,
including every off-diagonal coefficient pair. -/
theorem finiteSqueezedTrialMap_local_gaussian_error {M q : ℕ} {K : Type*}
    (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (hb : ∀ i : Fin M, ∀ j : Fin 3, ⟪b (Sum.inl i), pekarDerivativeField [j]⟫_ℂ = 0)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1)
    (x : Fin q → (Fin M ⊕ K →₀ ℕ))
    (hx : ∀ i, (finiteModeOccupationEquiv M K (x i)).2 = 0)
    (c e : Fin q → ℂ) {α : ℝ} (hα : 0 < α) (P y : Spatial.EuclideanSpace3)
    (hP : ‖P‖ ≤ Real.sqrt (2 * landauPekarMass) * α)
    (hy : ‖y‖ ≤ pekarTranslationVacuumRadius) :
    ‖⟪numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd x c),
        Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y)
          (numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd x e))⟫_ℂ -
      (Real.exp (-pekarGaussianCoefficient * α ^ 2 * ‖y‖ ^ 2) : ℂ) *
        ⟪numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd x c),
          numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd x e)⟫_ℂ‖ ≤
      pekarLocalWeylErrorPolynomial α y *
        Real.exp (-(pekarGaussianCoefficient / 2) * α ^ 2 * ‖y‖ ^ 2) *
        ‖numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd x c)‖ *
          ‖finiteSqueezedTrialMap b d hd x e‖ :=
  pekarRelativeWeyl_local_gaussian_error b hb _ _
    (finiteSqueezedTrialMap_vacuum_complement b d hd x hx c)
    (finiteSqueezedTrialMap_vacuum_complement b d hd x hx e) hα P y hP hy

end Spatial
