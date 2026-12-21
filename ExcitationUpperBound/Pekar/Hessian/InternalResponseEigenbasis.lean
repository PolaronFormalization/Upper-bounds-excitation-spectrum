import StrongCoupling.Analysis.Spectral.OrderedEigenbasis
import ExcitationUpperBound.Pekar.Hessian.ResponseOperatorInjectivity
import ExcitationUpperBound.Pekar.Hessian.ResponseOperatorGap
import ExcitationUpperBound.Analysis.RationalBoxNaturalBasis
import ExcitationUpperBound.Pekar.Field.FieldOrthogonalCovariance

/-! The internal response operator restricts K to the
translation complement, prove its infinite dimensionality, and construct its
ordered eigenbasis. No spectral input packet or state-existence premise. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace Spatial.Analysis
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

abbrev pekarInternalFieldSpace := hessianTranslationSpaceᗮ

lemma pekarInternalFieldSpace_invariant (x : F) (hx : x ∈ pekarInternalFieldSpace) :
    responseOperator x ∈ pekarInternalFieldSpace := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro w hw
  have hs : ⟪responseOperator w,x⟫_ℝ = ⟪w,responseOperator x⟫_ℝ :=
    responseOperator_traceEstimate.2.1.isSymmetric w x
  rw [← hs,responseOperator_eq_self_on_translationSpace w hw]
  exact hx w hw

/-- Restriction of the actual chosen field operator, not a supplied spectrum. -/
def internalResponseOperator : pekarInternalFieldSpace →L[ℝ] pekarInternalFieldSpace :=
  responseOperator.restrict pekarInternalFieldSpace_invariant

lemma internalResponseOperator_positive : internalResponseOperator.IsPositive :=
  ⟨responseOperator_traceEstimate.2.1.isSymmetric.restrict_invariant
    pekarInternalFieldSpace_invariant,
    fun x => responseOperator_traceEstimate.2.1.2 x.val⟩

lemma internalResponseOperator_compact : IsCompactOperator internalResponseOperator :=
  responseOperator_traceEstimate.1.restrict' pekarInternalFieldSpace_invariant

lemma internalResponseOperator_injective : Function.Injective internalResponseOperator := by
  intro x y h
  exact Subtype.ext (responseOperator_injective (congrArg Subtype.val h))

/-- Removing the actual finite translation span preserves infinite dimension. -/
theorem pekarInternalFieldSpace_not_finiteDimensional :
    ¬ FiniteDimensional ℝ pekarInternalFieldSpace := by
  intro hf
  letI := hf
  let S := hessianTranslationSpace
  letI : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range pekarChosenFieldRealSpatialGenerator)
  have hsup : S ⊔ Sᗮ = ⊤ := S.sup_orthogonal_of_hasOrthogonalProjection
  have htop : FiniteDimensional ℝ (⊤ : Submodule ℝ F) := by
    rw [← hsup]
    infer_instance
  letI := htop
  letI : FiniteDimensional ℝ F := Submodule.topEquiv.finiteDimensional
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℝ) _
    orthonormal_rationalFieldBasis.linearIndependent

/-- The total internal Hilbert basis with recursive decreasing eigenvalues. -/
def internalModeBasis : HilbertBasis ℕ ℝ pekarInternalFieldSpace :=
  StrongCoupling.Analysis.Spectral.PositiveCompactEigenfamily.hilbertBasis
    internalResponseOperator_positive internalResponseOperator_compact
    internalResponseOperator_injective pekarInternalFieldSpace_not_finiteDimensional

/-- The actual κ sequence, indexed from zero in Lean. -/
def internalResponseEigenvalue : ℕ → ℝ :=
  StrongCoupling.Analysis.Spectral.PositiveCompactEigenfamily.valueSequence
    internalResponseOperator_positive internalResponseOperator_compact
    internalResponseOperator_injective pekarInternalFieldSpace_not_finiteDimensional

lemma internalResponseEigenvalue_pos (n : ℕ) :
    0 < internalResponseEigenvalue n :=
  StrongCoupling.Analysis.Spectral.PositiveCompactEigenfamily.valueSequence_pos _ _ _ _ n

lemma internalResponseEigenvalue_antitone : Antitone internalResponseEigenvalue :=
  StrongCoupling.Analysis.Spectral.PositiveCompactEigenfamily.valueSequence_antitone _ _ _ _

lemma internalResponseEigenvalue_tendsto_zero :
    Filter.Tendsto internalResponseEigenvalue Filter.atTop (nhds 0) :=
  StrongCoupling.Analysis.Spectral.PositiveCompactEigenfamily.valueSequence_tendsto_zero _ _ _ _

lemma internalModeBasis_eigenvector (n : ℕ) :
    responseOperator (internalModeBasis n).val =
      internalResponseEigenvalue n • (internalModeBasis n).val := by
  have h := StrongCoupling.Analysis.Spectral.PositiveCompactEigenfamily.vectorSequence_eigenvector
    internalResponseOperator_positive internalResponseOperator_compact
    internalResponseOperator_injective pekarInternalFieldSpace_not_finiteDimensional n
  have hb : internalResponseOperator (internalModeBasis n) =
      internalResponseEigenvalue n • internalModeBasis n := by
    simpa only [internalModeBasis,
      StrongCoupling.Analysis.Spectral.PositiveCompactEigenfamily.hilbertBasis_apply,
      internalResponseEigenvalue] using h
  exact congrArg Subtype.val hb

lemma internalModeBasis_orthonormal :
    Orthonormal ℝ (fun n => (internalModeBasis n).val) :=
  ⟨fun n => internalModeBasis.orthonormal.norm_eq_one n,
    fun _ _ h => internalModeBasis.orthonormal.inner_eq_zero h⟩

/-- No internal eigenvalue can be the translation eigenvalue one. -/
theorem internalResponseEigenvalue_lt_one (n : ℕ) :
    internalResponseEigenvalue n < 1 := by
  let u := (internalModeBasis n).val
  have hu : ‖u‖ = 1 := internalModeBasis.orthonormal.norm_eq_one n
  have he : responseOperator u = internalResponseEigenvalue n • u :=
    internalModeBasis_eigenvector n
  have hb := responseOperator_quadratic_le_norm u
  rw [he,inner_smul_right,real_inner_self_eq_norm_sq,hu] at hb
  have hle : internalResponseEigenvalue n ≤ 1 := by simpa using hb
  by_contra hnot
  have hvalue : internalResponseEigenvalue n = 1 := le_antisymm hle (le_of_not_gt hnot)
  have hk : u ∈ (ContinuousLinearMap.id ℝ F - responseOperator).ker := by
    change u - responseOperator u = 0
    rw [he,hvalue,one_smul,sub_self]
  rw [hessian_kernel_eq_translationSpace] at hk
  have horth := (hessianTranslationSpace.mem_orthogonal u).mp
    (internalModeBasis n).property u hk
  rw [real_inner_self_eq_norm_sq,hu] at horth
  norm_num at horth

/-- The source's internal frequency, with zero-based κ₀ denoting κ₁. -/
def internalHessianFrequency : ℝ := Real.sqrt (1-internalResponseEigenvalue 0)

lemma internalHessianFrequency_pos : 0 < internalHessianFrequency :=
  Real.sqrt_pos.mpr (sub_pos.mpr (internalResponseEigenvalue_lt_one 0))

/-- The precise largest-eigenvalue gap, not merely an unspecified coercivity constant. -/
theorem internalResponseOperator_frequency_gap (x : pekarInternalFieldSpace) :
    internalHessianFrequency ^ 2 * ‖x‖ ^ 2 ≤
      ‖x‖ ^ 2 - ⟪x.val,responseOperator x.val⟫_ℝ := by
  have hb := StrongCoupling.Analysis.Spectral.PositiveCompactEigenfamily.vectorSequence_maximal
    internalResponseOperator_positive internalResponseOperator_compact
    internalResponseOperator_injective pekarInternalFieldSpace_not_finiteDimensional 0 x
    (fun j hj => by omega)
  change ⟪x.val,responseOperator x.val⟫_ℝ ≤
    internalResponseEigenvalue 0 * ‖x‖ ^ 2 at hb
  rw [internalHessianFrequency,Real.sq_sqrt
    (sub_nonneg.mpr (internalResponseEigenvalue_lt_one 0).le)]
  nlinarith

/-- Summability is inherited from the real response column estimate. -/
theorem internalResponseEigenvalue_summable : Summable internalResponseEigenvalue :=
  (responseOperator_eigenvalues_summable
    (fun n => (internalModeBasis n).val) internalModeBasis_orthonormal
    internalResponseEigenvalue internalModeBasis_eigenvector).2.1

/-- An auxiliary orthonormal basis of the already proved rank-three translation
space, used only to compute its basis-independent trace contribution. The
blueprint's literal calibrated derivative basis remains a separate obligation. -/
def pekarTranslationTraceBasis : OrthonormalBasis (Fin 3) ℝ hessianTranslationSpace := by
  letI : FiniteDimensional ℝ hessianTranslationSpace :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range pekarChosenFieldRealSpatialGenerator)
  exact (stdOrthonormalBasis ℝ hessianTranslationSpace).reindex
    (finCongr finrank_hessianTranslationSpace)

private lemma internal_trace_finite (N : ℕ) :
    3 + ∑ j ∈ Finset.range N, internalResponseEigenvalue j ≤
      (responsePositiveTrace responseOperator).toReal := by
  classical
  let e : Fin 3 ⊕ Fin N → F := Sum.elim
    (fun i => (pekarTranslationTraceBasis i).val)
    (fun j => (internalModeBasis j.val).val)
  have hon : Orthonormal ℝ e := by
    apply orthonormal_iff_ite.mpr
    rintro (i|i) (j|j)
    · have h := orthonormal_iff_ite.mp pekarTranslationTraceBasis.orthonormal i j
      change ⟪(pekarTranslationTraceBasis i).val,(pekarTranslationTraceBasis j).val⟫_ℝ = _ at h
      simpa only [e,Sum.elim_inl,Sum.inl.injEq] using h
    · have hzero := (hessianTranslationSpace.mem_orthogonal
        (internalModeBasis j.val).val).mp
        (internalModeBasis j.val).property _ (pekarTranslationTraceBasis i).property
      simpa only [e,Sum.elim_inl,Sum.elim_inr,Sum.inl_ne_inr,if_false] using hzero
    · have hzero := (hessianTranslationSpace.mem_orthogonal
        (internalModeBasis i.val).val).mp
        (internalModeBasis i.val).property _ (pekarTranslationTraceBasis j).property
      have hz := (real_inner_comm (internalModeBasis i.val).val
        (pekarTranslationTraceBasis j).val).symm.trans hzero
      simpa only [e,Sum.elim_inl,Sum.elim_inr,Sum.inr_ne_inl,if_false] using hz
    · have h := orthonormal_iff_ite.mp internalModeBasis_orthonormal i.val j.val
      simpa only [e,Sum.elim_inr,Sum.inr.injEq,Fin.val_inj] using h
  let q := (Fintype.equivFin (Fin 3 ⊕ Fin N)).symm
  have hp := responsePositiveTrace_family_le responseOperator (e ∘ q)
    (hon.comp q q.injective)
  have hp' : ENNReal.ofReal (∑ i, ⟪e i,responseOperator (e i)⟫_ℝ) ≤
      responsePositiveTrace responseOperator := by
    have hq := q.sum_comp (fun i => ⟪e i,responseOperator (e i)⟫_ℝ)
    simpa only [Function.comp_apply,hq] using hp
  have hleft (i : Fin 3) :
      ⟪e (Sum.inl i),responseOperator (e (Sum.inl i))⟫_ℝ = 1 := by
    change ⟪(pekarTranslationTraceBasis i).val,
      responseOperator (pekarTranslationTraceBasis i).val⟫_ℝ = 1
    have hn : ‖(pekarTranslationTraceBasis i).val‖ = 1 :=
      pekarTranslationTraceBasis.orthonormal.norm_eq_one i
    rw [responseOperator_eq_self_on_translationSpace _ (pekarTranslationTraceBasis i).property,
      real_inner_self_eq_norm_sq,hn]
    norm_num
  have hright (i : Fin N) :
      ⟪e (Sum.inr i),responseOperator (e (Sum.inr i))⟫_ℝ = internalResponseEigenvalue i.val := by
    change ⟪(internalModeBasis i.val).val,
      responseOperator (internalModeBasis i.val).val⟫_ℝ = _
    have hn : ‖(internalModeBasis i.val).val‖ = 1 :=
      internalModeBasis.orthonormal.norm_eq_one i.val
    rw [internalModeBasis_eigenvector,inner_smul_right,real_inner_self_eq_norm_sq,hn]
    simp
  rw [Fintype.sum_sum_type] at hp'
  simp_rw [hleft,hright] at hp'
  have hsum : (∑ i : Fin 3, (1 : ℝ)) = 3 := by norm_num
  rw [hsum,Fin.sum_univ_eq_sum_range] at hp'
  have hnon : 0 ≤ 3 + ∑ j ∈ Finset.range N, internalResponseEigenvalue j := by
    exact add_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
      (internalResponseEigenvalue_pos j).le)
  have ht := ENNReal.toReal_mono responseOperator_traceEstimate.2.2 hp'
  rwa [ENNReal.toReal_ofReal hnon] at ht

/-- All three translation modes contribute one to the same positive trace. -/
theorem internalResponseOperator_trace_with_translation_modes :
    3 + ∑' j, internalResponseEigenvalue j ≤
      (responsePositiveTrace responseOperator).toReal := by
  have hsum : (∑' j, internalResponseEigenvalue j) ≤
      (responsePositiveTrace responseOperator).toReal - 3 := by
    apply Real.tsum_le_of_sum_range_le (fun j => (internalResponseEigenvalue_pos j).le)
    intro N
    have h := internal_trace_finite N
    linarith
  linarith

/-- The literal normalized translation modes belong to the actual K=1 space. -/
lemma pekarFieldTranslationMode_eigenvector (j : Fin 3) :
    responseOperator (pekarFieldTranslationMode j) = pekarFieldTranslationMode j := by
  apply responseOperator_eq_self_on_translationSpace
  rw [← span_pekarFieldTranslationMode]
  exact Submodule.subset_span ⟨j,rfl⟩

lemma internalModeBasis_translation_orthogonal (j : Fin 3) (n : ℕ) :
    ⟪pekarFieldTranslationMode j,(internalModeBasis n).val⟫_ℝ = 0 := by
  have hm : pekarFieldTranslationMode j ∈ hessianTranslationSpace := by
    rw [← span_pekarFieldTranslationMode]
    exact Submodule.subset_span ⟨j,rfl⟩
  exact (hessianTranslationSpace.mem_orthogonal _).mp
    (internalModeBasis n).property _ hm

/-- The actual three translation vectors together with the internal vectors
are total in the original real field; no replacement translation basis occurs. -/
theorem pekarHessian_translation_internal_total (x : F)
    (ht : ∀ j, ⟪pekarFieldTranslationMode j,x⟫_ℝ = 0)
    (hi : ∀ n, ⟪(internalModeBasis n).val,x⟫_ℝ = 0) : x = 0 := by
  have hx : x ∈ pekarInternalFieldSpace := by
    change x ∈ hessianTranslationSpaceᗮ
    rw [← span_pekarFieldTranslationMode]
    apply (Submodule.mem_orthogonal' _ _).mpr
    have hle : Submodule.span ℝ (Set.range pekarFieldTranslationMode) ≤ (innerSL ℝ x).ker := by
      apply Submodule.span_le.mpr
      rintro y ⟨j,rfl⟩
      change ⟪x,pekarFieldTranslationMode j⟫_ℝ = 0
      have hc : ⟪x,pekarFieldTranslationMode j⟫_ℝ = ⟪pekarFieldTranslationMode j,x⟫_ℝ :=
        real_inner_comm _ _
      exact hc.trans (ht j)
    exact fun y hy => hle hy
  let y : pekarInternalFieldSpace := ⟨x,hx⟩
  have hy : y = 0 := by
    apply internalModeBasis.repr.injective
    ext n
    rw [internalModeBasis.repr_apply_apply]
    have hh : ⟪internalModeBasis n,y⟫_ℝ = 0 := hi n
    simpa using hh
  exact congrArg Subtype.val hy

/-- The manuscript's literal three-mode orthogonal projection. -/
def pekarFieldTranslationProjection : F →L[ℝ] F :=
  ∑ j : Fin 3, (innerSL ℝ (pekarFieldTranslationMode j)).smulRight (pekarFieldTranslationMode j)

lemma pekarFieldTranslationProjection_apply (x : F) :
    pekarFieldTranslationProjection x =
      ∑ j : Fin 3, ⟪pekarFieldTranslationMode j,x⟫_ℝ • pekarFieldTranslationMode j := by
  simp only [pekarFieldTranslationProjection,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply]

lemma pekarFieldTranslationProjection_inner (j : Fin 3) (x : F) :
    ⟪pekarFieldTranslationMode j,pekarFieldTranslationProjection x⟫_ℝ =
      ⟪pekarFieldTranslationMode j,x⟫_ℝ := by
  rw [pekarFieldTranslationProjection_apply]
  exact pekarFieldTranslationMode_orthonormal.inner_right_fintype _ j

lemma mem_pekarInternalFieldSpace_iff (x : F) :
    x ∈ pekarInternalFieldSpace ↔ ∀ j, ⟪pekarFieldTranslationMode j,x⟫_ℝ = 0 := by
  change x ∈ hessianTranslationSpaceᗮ ↔ _
  rw [← span_pekarFieldTranslationMode]
  constructor
  · intro hx j
    exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨j,rfl⟩)
  · intro hx
    apply (Submodule.mem_orthogonal' _ _).mpr
    have hle : Submodule.span ℝ (Set.range pekarFieldTranslationMode) ≤ (innerSL ℝ x).ker := by
      apply Submodule.span_le.mpr
      rintro y ⟨j,rfl⟩
      change ⟪x,pekarFieldTranslationMode j⟫_ℝ = 0
      have hc : ⟪x,pekarFieldTranslationMode j⟫_ℝ = ⟪pekarFieldTranslationMode j,x⟫_ℝ := real_inner_comm _ _
      exact hc.trans (hx j)
    exact fun y hy => hle hy

/-- The original internal subspace is exactly the kernel of the literal Π. -/
theorem pekarFieldTranslationProjection_kernel :
    pekarFieldTranslationProjection.ker = pekarInternalFieldSpace := by
  ext x
  change pekarFieldTranslationProjection x = 0 ↔ x ∈ pekarInternalFieldSpace
  rw [mem_pekarInternalFieldSpace_iff]
  constructor
  · intro hx j
    have h := pekarFieldTranslationProjection_inner j x
    rw [hx,inner_zero_right] at h
    exact h.symm
  · intro hx
    simp only [pekarFieldTranslationProjection_apply,hx,zero_smul,Finset.sum_const_zero]

lemma responseOperator_translationProjection (x : F) :
    responseOperator (pekarFieldTranslationProjection x) = pekarFieldTranslationProjection x := by
  simp only [pekarFieldTranslationProjection_apply,map_sum,map_smul,
    pekarFieldTranslationMode_eigenvector]

lemma pekarFieldTranslationProjection_response (x : F) :
    pekarFieldTranslationProjection (responseOperator x) = pekarFieldTranslationProjection x := by
  simp only [pekarFieldTranslationProjection_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hs : ⟪responseOperator (pekarFieldTranslationMode j),x⟫_ℝ =
      ⟪pekarFieldTranslationMode j,responseOperator x⟫_ℝ :=
    responseOperator_traceEstimate.2.1.isSymmetric _ _
  rw [pekarFieldTranslationMode_eigenvector] at hs
  rw [← hs]

lemma pekarFieldTranslationProjection_mode (j : Fin 3) :
    pekarFieldTranslationProjection (pekarFieldTranslationMode j) = pekarFieldTranslationMode j := by
  simp only [pekarFieldTranslationProjection_apply,
    orthonormal_iff_ite.mp pekarFieldTranslationMode_orthonormal,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

lemma pekarFieldTranslationProjection_range :
    pekarFieldTranslationProjection.range = hessianTranslationSpace := by
  apply le_antisymm
  · rintro y ⟨x,rfl⟩
    change pekarFieldTranslationProjection x ∈ hessianTranslationSpace
    rw [pekarFieldTranslationProjection_apply]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    rw [← span_pekarFieldTranslationMode]
    exact Submodule.subset_span ⟨j,rfl⟩
  · rw [← span_pekarFieldTranslationMode]
    apply Submodule.span_le.mpr
    rintro y ⟨j,rfl⟩
    exact ⟨pekarFieldTranslationMode j,pekarFieldTranslationProjection_mode j⟩

lemma pekarFieldTranslationProjection_idempotent (x : F) :
    pekarFieldTranslationProjection (pekarFieldTranslationProjection x) = pekarFieldTranslationProjection x := by
  rw [pekarFieldTranslationProjection_apply (pekarFieldTranslationProjection x)]
  simp only [pekarFieldTranslationProjection_inner]
  exact (pekarFieldTranslationProjection_apply x).symm

lemma sub_pekarFieldTranslationProjection_mem (x : F) :
    x-pekarFieldTranslationProjection x ∈ pekarInternalFieldSpace := by
  rw [mem_pekarInternalFieldSpace_iff]
  intro j
  rw [inner_sub_right,pekarFieldTranslationProjection_inner,sub_self]

end Spatial.Analysis
