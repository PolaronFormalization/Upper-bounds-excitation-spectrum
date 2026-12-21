import ExcitationUpperBound.Pekar.Hessian.HessianTrace

/-! Complementary gap, infinite rank, and the exact translation multiplicity
for the original real Hessian and its verified complex extension. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace Spatial.Analysis
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

lemma complexResponseOperator_injective : Function.Injective complexResponseOperator :=
  realFieldOperatorComplexification_injective _ responseOperator_injective

theorem responseOperator_range_not_finiteDimensional :
    ¬ FiniteDimensional ℝ responseOperator.range := by
  intro h
  letI := h
  let T : F →ₗ[ℝ] responseOperator.range := responseOperator.toLinearMap.rangeRestrict
  have hT : Function.Injective T := by
    intro f g he
    exact responseOperator_injective (congrArg Subtype.val he)
  haveI : FiniteDimensional ℝ F := FiniteDimensional.of_injective T hT
  exact pekarInternalFieldSpace_not_finiteDimensional inferInstance

lemma responseOperator_one_eigenspace :
    Module.End.eigenspace responseOperator.toLinearMap 1 = hessianTranslationSpace := by
  rw [← hessian_kernel_eq_translationSpace]
  ext x
  simp only [Module.End.mem_eigenspace_iff,one_smul,LinearMap.mem_ker]
  change responseOperator x = x ↔ x-responseOperator x = 0
  rw [sub_eq_zero]
  exact eq_comm

lemma responseOperator_one_multiplicity :
    Module.finrank ℝ (Module.End.eigenspace responseOperator.toLinearMap 1) = 3 := by
  rw [responseOperator_one_eigenspace,finrank_hessianTranslationSpace]

lemma complexResponseOperator_one_multiplicity :
    FiniteDimensional ℂ (Module.End.eigenspace complexResponseOperator.toLinearMap 1) ∧
      Module.finrank ℂ (Module.End.eigenspace complexResponseOperator.toLinearMap 1) = 3 := by
  haveI : FiniteDimensional ℝ (Module.End.eigenspace responseOperator.toLinearMap 1) := by
    rw [responseOperator_one_eigenspace]
    exact Module.Finite.span_of_finite ℝ (Set.finite_range pekarChosenFieldRealSpatialGenerator)
  have h := realFieldOperatorComplexification_eigenspace_dimension responseOperator (1 : ℝ)
  have ht (z : ℂ) (hz : z = ((1 : ℝ) : ℂ)) :
      FiniteDimensional ℂ (Module.End.eigenspace complexResponseOperator.toLinearMap z) ∧
      Module.finrank ℂ (Module.End.eigenspace complexResponseOperator.toLinearMap z) =
        Module.finrank ℝ (Module.End.eigenspace responseOperator.toLinearMap 1) := by
    subst z
    exact h
  have hh := ht 1 Complex.ofReal_one.symm
  exact ⟨hh.1,hh.2.trans responseOperator_one_multiplicity⟩

/-- The same explicit gap on the original complex translation complement. -/
theorem complexResponseOperator_frequency_gap (f : Spatial.OnePhonon)
    (hf : ∀ j, ⟪hessianRealFieldInclusion (pekarFieldTranslationMode j),f⟫_ℂ = 0) :
    internalHessianFrequency^2 * ‖f‖^2 ≤
      ‖f‖^2 - (⟪f,complexResponseOperator f⟫_ℂ).re := by
  have hn : HasSum (fun i => ‖pekarHessianComplexBasis.repr f i‖^2) (‖f‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,pekarHessianComplexBasis.repr.norm_map] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (pekarHessianComplexBasis.repr f)
  have hk := pekarHessianComplexBasis.diagonalMultiplier_quadratic_hasSum
    (responseEigenvalueWeights ℂ) responseEigenvalueWeight (fun _ => rfl) f
  rw [← complexResponseOperator_diagonal] at hk
  have hcomp := hn.sub hk
  have hw : internalHessianFrequency^2 = 1-internalResponseEigenvalue 0 := by
    rw [← pekarInternalModeFrequency_zero]
    exact pekarInternalModeFrequency_sq 0
  have ht (i : Fin 3 ⊕ ℕ) :
      internalHessianFrequency^2 * ‖pekarHessianComplexBasis.repr f i‖^2 ≤
      ‖pekarHessianComplexBasis.repr f i‖^2 -
        responseEigenvalueWeight i * ‖pekarHessianComplexBasis.repr f i‖^2 := by
    cases i with
    | inl j =>
      have hz : pekarHessianComplexBasis.repr f (Sum.inl j) = 0 := by
        rw [pekarHessianComplexBasis.repr_apply_apply]
        simpa only [pekarHessianComplexBasis_apply,pekarHessianComplexFamily,
          pekarHessianRealFamily,Sum.elim_inl] using hf j
      rw [hz]
      simp
    | inr n =>
      change _ ≤ _ - internalResponseEigenvalue n * _
      rw [hw]
      have hh := mul_le_mul_of_nonneg_right
        (internalResponseEigenvalue_antitone (Nat.zero_le n))
        (sq_nonneg ‖pekarHessianComplexBasis.repr f (Sum.inr n)‖)
      nlinarith
  have h := Summable.tsum_le_tsum ht (hn.mul_left (internalHessianFrequency^2)).summable hcomp.summable
  rw [(hn.mul_left (internalHessianFrequency^2)).tsum_eq,hcomp.tsum_eq] at h
  exact h

/-- Exact source consequences, with no supplied gap or injectivity assumption. -/
theorem responseOperator_spectral_properties :
    Function.Injective responseOperator ∧
    ¬ FiniteDimensional ℝ responseOperator.range ∧
    Module.finrank ℝ (Module.End.eigenspace responseOperator.toLinearMap 1) = 3 ∧
    Summable (fun n => 1-pekarInternalModeFrequency n) ∧
    0 < internalHessianFrequency ∧
    (∀ x : pekarInternalFieldSpace, internalHessianFrequency^2 * ‖x‖^2 ≤
      ‖x‖^2-⟪x.val,responseOperator x.val⟫_ℝ) := by
  exact ⟨responseOperator_injective,responseOperator_range_not_finiteDimensional,
    responseOperator_one_multiplicity,pekarInternalModeFrequency_defect_summable,
    internalHessianFrequency_pos,internalResponseOperator_frequency_gap⟩

end Spatial.Analysis
