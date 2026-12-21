import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffResponse
import ExcitationUpperBound.Trial.Translation.RelativeFieldBounds

/-!
# Translation projection of the actual relative Pekar field

The complex translation projection is the complement of the canonical
internal projection.  All estimates below concern the literal field
appearing in the physical Weyl displacement.
-/

noncomputable section

namespace Spatial

open Analysis Bosons MeasureTheory
open scoped InnerProductSpace BigOperators

/-- Orthogonal projection onto the three complex translation directions. -/
def pekarComplexTranslationProjection : OnePhonon →L[ℂ] OnePhonon :=
  ContinuousLinearMap.id ℂ OnePhonon - pekarComplexInternalProjection

theorem pekarComplexTranslationProjection_apply (f : OnePhonon) :
    pekarComplexTranslationProjection f = f - pekarComplexInternalProjection f := rfl

theorem pekarComplexTranslationProjection_eq_complexification :
    pekarComplexTranslationProjection =
      realFieldOperatorComplexification pekarFieldTranslationProjection := by
  rw [pekarComplexTranslationProjection, pekarComplexInternalProjection_eq_sub_translation]
  abel

theorem pekarComplexTranslationProjection_inclusion
    (f : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :
    pekarComplexTranslationProjection (hessianRealFieldInclusion f) =
      hessianRealFieldInclusion (pekarFieldTranslationProjection f) := by
  rw [pekarComplexTranslationProjection_eq_complexification,
    realFieldOperatorComplexification_inclusion]

theorem pekarComplexTranslationProjection_basis (i : Fin 3 ⊕ ℕ) :
    pekarComplexTranslationProjection (pekarHessianComplexBasis i) =
      ((1 - pekarInternalProjectionWeight i : ℝ) : ℂ) • pekarHessianComplexBasis i := by
  rw [pekarComplexTranslationProjection_apply, pekarComplexInternalProjection_basis]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]

theorem pekarComplexTranslationProjection_sum (f : OnePhonon) :
    pekarComplexTranslationProjection f = ∑ j : Fin 3,
      ⟪pekarHessianComplexBasis (Sum.inl j), f⟫_ℂ • pekarHessianComplexBasis (Sum.inl j) := by
  have he : pekarComplexTranslationProjection = ∑ j : Fin 3,
      (innerSL ℂ (pekarHessianComplexBasis (Sum.inl j))).smulRight
        (pekarHessianComplexBasis (Sum.inl j)) := by
    apply pekarHessianComplexBasis.continuousLinearMap_ext
    intro i
    rw [pekarComplexTranslationProjection_basis]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, orthonormal_iff_ite.mp pekarHessianComplexBasis.orthonormal]
    rcases i with j | n
    · simp [pekarInternalProjectionWeight, ite_smul]
    · simp [pekarInternalProjectionWeight]
  rw [he]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]

theorem pekarComplexInternalProjection_apply_twice (f : OnePhonon) :
    pekarComplexInternalProjection (pekarComplexInternalProjection f) =
      pekarComplexInternalProjection f :=
  congrArg (fun A : OnePhonon →L[ℂ] OnePhonon => A f)
    pekarComplexInternalProjection_idempotent

theorem pekarComplexProjection_orthogonal (f g : OnePhonon) :
    ⟪pekarComplexTranslationProjection f, pekarComplexInternalProjection g⟫_ℂ = 0 := by
  rw [pekarComplexTranslationProjection_apply, inner_sub_left]
  have hs := pekarComplexInternalProjection_isPositive.isSymmetric f
    (pekarComplexInternalProjection g)
  change ⟪pekarComplexInternalProjection f, pekarComplexInternalProjection g⟫_ℂ =
    ⟪f, pekarComplexInternalProjection (pekarComplexInternalProjection g)⟫_ℂ at hs
  rw [pekarComplexInternalProjection_apply_twice] at hs
  rw [hs, sub_self]

theorem pekarComplexProjection_norm_sq (f : OnePhonon) :
    ‖f‖ ^ 2 = ‖pekarComplexTranslationProjection f‖ ^ 2 +
      ‖pekarComplexInternalProjection f‖ ^ 2 := by
  have he : f = pekarComplexTranslationProjection f + pekarComplexInternalProjection f := by
    rw [pekarComplexTranslationProjection_apply]
    abel
  conv_lhs => rw [he]
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (pekarComplexProjection_orthogonal f f)

theorem pekarComplexTranslationProjection_norm_le (f : OnePhonon) :
    ‖pekarComplexTranslationProjection f‖ ≤ ‖f‖ := by
  have h := pekarComplexProjection_norm_sq f
  nlinarith [sq_nonneg ‖pekarComplexInternalProjection f‖,
    norm_nonneg (pekarComplexTranslationProjection f), norm_nonneg f]

theorem pekarComplexInternalProjection_norm_apply_le (f : OnePhonon) :
    ‖pekarComplexInternalProjection f‖ ≤ ‖f‖ :=
  (pekarComplexInternalProjection.le_opNorm f).trans (by
    simpa using mul_le_mul_of_nonneg_right pekarComplexInternalProjection_norm_le (norm_nonneg f))

theorem pekarTranslationMode_derivative (j : Fin 3) :
    pekarHessianComplexBasis (Sum.inl j) =
      (Real.sqrt pekarFieldTranslationGramConstant)⁻¹ • pekarDerivativeField [j] := by
  simp only [pekarHessianComplexBasis_apply, pekarHessianComplexFamily,
    pekarHessianRealFamily, Sum.elim_inl, pekarFieldTranslationMode, map_smul,
    pekarChosenFieldRealSpatialGenerator_inclusion]
  rw [pekarDerivativeField, pekarFieldDerivative_translationGenerator]
  simp only [neg_smul, smul_neg]

theorem pekarComplexInternalProjection_derivative (j : Fin 3) :
    pekarComplexInternalProjection (pekarDerivativeField [j]) = 0 := by
  have h := pekarComplexInternalProjection_basis (Sum.inl j)
  rw [pekarTranslationMode_derivative] at h
  simp only [pekarInternalProjectionWeight, Sum.elim_inl, Complex.ofReal_zero,
    zero_smul, pekarComplexInternalProjection.map_smul_of_tower] at h
  exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (ne_of_gt
    (Real.sqrt_pos.mpr pekarFieldTranslationGramConstant_pos)))

theorem pekarComplexTranslationProjection_derivative (j : Fin 3) :
    pekarComplexTranslationProjection (pekarDerivativeField [j]) = pekarDerivativeField [j] := by
  rw [pekarComplexTranslationProjection_apply, pekarComplexInternalProjection_derivative, sub_zero]

theorem pekarComplexTranslationProjection_orthogonal_of_derivatives
    (f g : OnePhonon) (hf : ∀ j : Fin 3, ⟪f, pekarDerivativeField [j]⟫_ℂ = 0) :
    ⟪f, pekarComplexTranslationProjection g⟫_ℂ = 0 := by
  rw [pekarComplexTranslationProjection_sum, inner_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [inner_smul_right, pekarTranslationMode_derivative,
    inner_smul_right_eq_smul, hf j, smul_zero, mul_zero]

/-- The internal component of the real translation difference is quadratic. -/
theorem pekarComplexInternalProjection_real_difference (y : Spatial.EuclideanSpace3) :
    ‖pekarComplexInternalProjection (hessianRealFieldInclusion
      (pekarRealTranslationDifference y))‖ ≤ ‖y‖ ^ 2 * pekarDerivativeNormSum 2 [] := by
  have hz : pekarComplexInternalProjection (∑ j : Fin 3, y j • pekarDerivativeField [j]) = 0 := by
    simp only [map_sum, pekarComplexInternalProjection.map_smul_of_tower, pekarComplexInternalProjection_derivative,
      smul_zero, Finset.sum_const_zero]
  have he : pekarComplexInternalProjection (hessianRealFieldInclusion
      (pekarRealTranslationDifference y)) =
      pekarComplexInternalProjection (hessianRealFieldInclusion
        (pekarRealTranslationDifference y) - ∑ j : Fin 3, y j • pekarDerivativeField [j]) := by
    rw [map_sub, hz, sub_zero]
  rw [he]
  apply (pekarComplexInternalProjection_norm_apply_le _).trans
  have h := pekarRealTranslationDifference_first_remainder y
  rw [← norm_hessianRealFieldInclusion] at h
  simpa only [map_sub, map_sum, map_smul, pekarDerivativeField] using h

/-- The exact internal component of the physical relative field has a
quadratic real remainder and the controlled imaginary momentum correction. -/
theorem pekarComplexInternalProjection_relative_norm (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    ‖pekarComplexInternalProjection (pekarRelativeField α P y)‖ ≤
      ‖y‖ ^ 2 * pekarDerivativeNormSum 2 [] +
        (α ^ 2 * landauPekarMass)⁻¹ * ‖P‖ * pekarDerivativeNormSum 2 [] * ‖y‖ := by
  have hz : pekarComplexInternalProjection (∑ j : Fin 3, y j • pekarDerivativeField [j]) = 0 := by
    simp only [map_sum, pekarComplexInternalProjection.map_smul_of_tower, pekarComplexInternalProjection_derivative,
      smul_zero, Finset.sum_const_zero]
  have h := pekarComplexInternalProjection_norm_apply_le
    (pekarRelativeField α P y - ∑ j : Fin 3, y j • pekarDerivativeField [j])
  rw [map_sub, hz, sub_zero] at h
  exact h.trans (pekarRelativeField_first_remainder α P y)

/-- The projected real difference has the same quadratic coefficient,
with a fourth-order remainder. -/
theorem pekarComplexTranslationProjection_real_quartic (y : Spatial.EuclideanSpace3) :
    |‖pekarComplexTranslationProjection (hessianRealFieldInclusion
      (pekarRealTranslationDifference y))‖ ^ 2 / 2 -
        pekarGaussianCoefficient * ‖y‖ ^ 2| ≤
      pekarSqueezedQuarticConstant * ‖y‖ ^ 4 := by
  have hsplit := pekarComplexProjection_norm_sq
    (hessianRealFieldInclusion (pekarRealTranslationDifference y))
  rw [norm_hessianRealFieldInclusion, pekarRealTranslationDifference_norm_sq] at hsplit
  have hq := pekarComplexInternalProjection_real_difference y
  have hqsq := mul_self_le_mul_self (norm_nonneg _) hq
  have hr := pekarTranslationDefect_quartic_remainder y
  have hrr := abs_le.mp hr
  rw [pekarGaussianCoefficient_eq_half_derivativeGram]
  apply abs_le.mpr
  dsimp only [pekarSqueezedQuarticConstant]
  constructor <;> nlinarith only [hsplit, hqsq, hrr.1, hrr.2,
    sq_nonneg ‖pekarComplexInternalProjection
      (hessianRealFieldInclusion (pekarRealTranslationDifference y))‖]

/-- The translation projection preserves the real-imaginary decomposition. -/
theorem pekarComplexTranslationProjection_relative_norm_sq
    (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    ‖pekarComplexTranslationProjection (pekarRelativeField α P y)‖ ^ 2 =
      ‖pekarComplexTranslationProjection
        (hessianRealFieldInclusion (pekarRealTranslationDifference y))‖ ^ 2 +
      ‖pekarComplexTranslationProjection
        (hessianRealFieldInclusion (pekarMomentumTranslationDifference α P y))‖ ^ 2 := by
  rw [pekarRelativeField_real_imaginary, map_sub, map_smul,
    pekarComplexTranslationProjection_inclusion,
    pekarComplexTranslationProjection_inclusion,
    norm_sq_negative_imaginary_shift]
  rw [hessianRealFieldInclusion_inner]
  exact Complex.ofReal_im _

/-- The fixed coefficient in the physical momentum-range bound. -/
def pekarMomentumTranslationNormConstant : ℝ :=
  Real.sqrt (2 * landauPekarMass) * pekarDerivativeNormSum 2 [] / landauPekarMass

theorem pekarMomentumTranslationNormConstant_nonneg :
    0 ≤ pekarMomentumTranslationNormConstant := by
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pekarDerivativeNormSum_nonneg _ _))
    landauPekarMass_pos.le

theorem pekarMomentumTranslationDifference_physical_norm
    {α : ℝ} (hα : 0 < α) (P y : Spatial.EuclideanSpace3)
    (hP : ‖P‖ ≤ Real.sqrt (2 * landauPekarMass) * α) :
    ‖pekarMomentumTranslationDifference α P y‖ ≤
      pekarMomentumTranslationNormConstant / α * ‖y‖ := by
  have h := pekarMomentumTranslationDifference_norm_le α P y
  have hr : 0 ≤ (α ^ 2 * landauPekarMass)⁻¹ := by positivity [landauPekarMass_pos]
  calc
    _ ≤ (α ^ 2 * landauPekarMass)⁻¹ * ‖P‖ *
        pekarDerivativeNormSum 2 [] * ‖y‖ := h
    _ ≤ (α ^ 2 * landauPekarMass)⁻¹ * (Real.sqrt (2 * landauPekarMass) * α) *
        pekarDerivativeNormSum 2 [] * ‖y‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hP hr) (pekarDerivativeNormSum_nonneg _ _)) (norm_nonneg _)
    _ = _ := by
      dsimp only [pekarMomentumTranslationNormConstant]
      field_simp
      <;> ring

/-- The translation-vacuum exponent occurring in the exact local Weyl split. -/
def pekarTranslationVacuumExponent (α : ℝ) (P y : Spatial.EuclideanSpace3) : ℝ :=
  ‖pekarComplexTranslationProjection (pekarRelativeField α P y)‖ ^ 2 / 2

theorem pekarTranslationVacuumExponent_nonneg (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    0 ≤ pekarTranslationVacuumExponent α P y := by
  unfold pekarTranslationVacuumExponent
  positivity

/-- Concrete local exponent error, including the imaginary momentum shift. -/
theorem pekarTranslationVacuumExponent_remainder
    {α : ℝ} (hα : 0 < α) (P y : Spatial.EuclideanSpace3)
    (hP : ‖P‖ ≤ Real.sqrt (2 * landauPekarMass) * α) :
    |pekarTranslationVacuumExponent α P y - pekarGaussianCoefficient * ‖y‖ ^ 2| ≤
      (pekarMomentumTranslationNormConstant ^ 2 / (2 * α ^ 2)) * ‖y‖ ^ 2 +
        pekarSqueezedQuarticConstant * ‖y‖ ^ 4 := by
  have hr := pekarComplexTranslationProjection_real_quartic y
  have hi : ‖pekarComplexTranslationProjection
      (hessianRealFieldInclusion (pekarMomentumTranslationDifference α P y))‖ ≤
      pekarMomentumTranslationNormConstant / α * ‖y‖ := by
    calc
      _ ≤ ‖hessianRealFieldInclusion (pekarMomentumTranslationDifference α P y)‖ :=
        pekarComplexTranslationProjection_norm_le _
      _ = ‖pekarMomentumTranslationDifference α P y‖ := norm_hessianRealFieldInclusion _
      _ ≤ _ := pekarMomentumTranslationDifference_physical_norm hα P y hP
  have hisq := mul_self_le_mul_self (norm_nonneg _) hi
  have he : (pekarMomentumTranslationNormConstant / α * ‖y‖) *
      (pekarMomentumTranslationNormConstant / α * ‖y‖) / 2 =
      pekarMomentumTranslationNormConstant ^ 2 / (2 * α ^ 2) * ‖y‖ ^ 2 := by ring
  have hib : ‖pekarComplexTranslationProjection
      (hessianRealFieldInclusion (pekarMomentumTranslationDifference α P y))‖ ^ 2 / 2 ≤
      pekarMomentumTranslationNormConstant ^ 2 / (2 * α ^ 2) * ‖y‖ ^ 2 := by
    rw [← he]
    nlinarith only [hisq]
  rw [pekarTranslationVacuumExponent, pekarComplexTranslationProjection_relative_norm_sq]
  apply abs_le.mpr
  have hrr := abs_le.mp hr
  have hinon : 0 ≤ pekarMomentumTranslationNormConstant ^ 2 / (2 * α ^ 2) * ‖y‖ ^ 2 := by positivity
  constructor <;> nlinarith only [hrr.1, hrr.2, hib, hinon,
    sq_nonneg ‖pekarComplexTranslationProjection
      (hessianRealFieldInclusion (pekarMomentumTranslationDifference α P y))‖]

/-- A fixed neighborhood has a uniform positive translation-vacuum
Gaussian rate, for all couplings and all momenta. -/
theorem pekarTranslationVacuumExponent_local_lower :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ (α : ℝ) (P y : Spatial.EuclideanSpace3), ‖y‖ ≤ r →
      (pekarGaussianCoefficient / 2) * ‖y‖ ^ 2 ≤ pekarTranslationVacuumExponent α P y := by
  let Q := pekarSqueezedQuarticConstant
  let b := pekarGaussianCoefficient
  have hQ : 0 ≤ Q := pekarSqueezedQuarticConstant_nonneg
  have hb : 0 < b := pekarGaussianCoefficient_pos
  let r := min 1 (b / (2 * (Q + 1)))
  have hr : 0 < r := lt_min (by norm_num) (div_pos hb (by positivity))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrb : r * (2 * (Q + 1)) ≤ b := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨r, hr, hr1, ?_⟩
  intro α P y hy
  have hyn : 0 ≤ ‖y‖ := norm_nonneg _
  have hy1 : ‖y‖ ≤ 1 := hy.trans hr1
  have hy2 : ‖y‖ ^ 2 ≤ r := by nlinarith only [hy, hy1, hyn]
  have hQr : Q * ‖y‖ ^ 2 ≤ b / 2 := by
    nlinarith only [hrb, hr.le, mul_le_mul_of_nonneg_left hy2 hQ]
  have hQr4 := mul_le_mul_of_nonneg_right hQr (sq_nonneg ‖y‖)
  have hreal := (abs_le.mp (pekarComplexTranslationProjection_real_quartic y)).1
  rw [pekarTranslationVacuumExponent, pekarComplexTranslationProjection_relative_norm_sq]
  change b / 2 * ‖y‖ ^ 2 ≤ _
  change -(Q * ‖y‖ ^ 4) ≤ _ - b * ‖y‖ ^ 2 at hreal
  nlinarith only [hreal, hQr4,
    sq_nonneg ‖pekarComplexTranslationProjection
      (hessianRealFieldInclusion (pekarMomentumTranslationDifference α P y))‖]

end Spatial
