import ExcitationUpperBound.Pekar.Hessian.InternalResponseColumnBound
import ExcitationUpperBound.Analysis.RealFieldOperatorComplexification
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Operator.Mul

/-! Diagonal square root of the original Hessian. Bounded coordinate
multiplication reuses mathlib lp.holderL at exponents ∞,2,2. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal NNReal

namespace HilbertBasis
variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Bounded diagonal multiplication transported through the original Hilbert basis. -/
def diagonalMultiplier (b : HilbertBasis ι 𝕜 H) (w : lp (fun _ : ι => 𝕜) ∞) : H →L[𝕜] H :=
  b.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    (((lp.holderL (p := ∞) (q := 2) 2
      (fun _ : ι => ContinuousLinearMap.mul 𝕜 𝕜)
      (K := 1) (fun _ => ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜)) w).comp
        b.repr.toLinearIsometry.toContinuousLinearMap)

lemma diagonalMultiplier_repr (b : HilbertBasis ι 𝕜 H) (w : lp (fun _ : ι => 𝕜) ∞)
    (x : H) (i : ι) : b.repr (b.diagonalMultiplier w x) i = w i * b.repr x i := by
  change b.repr (b.repr.symm _) i = _
  rw [b.repr.apply_symm_apply]
  rfl

lemma diagonalMultiplier_basis (b : HilbertBasis ι 𝕜 H) (w : lp (fun _ : ι => 𝕜) ∞)
    (i : ι) : b.diagonalMultiplier w (b i) = w i • b i := by
  classical
  apply b.repr.injective
  ext j
  rw [diagonalMultiplier_repr,map_smul,b.repr_self]
  by_cases h : i = j
  · subst j
    simp
  · simp [EuclideanSpace.single,lp.single,h]

lemma diagonalMultiplier_norm_le (b : HilbertBasis ι 𝕜 H) (w : lp (fun _ : ι => 𝕜) ∞) :
    ‖b.diagonalMultiplier w‖ ≤ ‖w‖ := by
  let M := lp.holderL (p := ∞) (q := 2) 2
    (fun _ : ι => ContinuousLinearMap.mul 𝕜 𝕜)
    (K := 1) (fun _ => ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜)
  have hM : ‖M‖ ≤ 1 := lp.norm_holderL_le _ _ _
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w)
  intro x
  change ‖b.repr.symm (M w (b.repr x))‖ ≤ _
  rw [b.repr.symm.norm_map]
  calc
    _ ≤ ‖M w‖ * ‖b.repr x‖ := (M w).le_opNorm _
    _ ≤ (‖M‖ * ‖w‖) * ‖b.repr x‖ := mul_le_mul_of_nonneg_right (M.le_opNorm w) (norm_nonneg _)
    _ ≤ (1 * ‖w‖) * ‖b.repr x‖ := by gcongr
    _ = _ := by rw [b.repr.norm_map,one_mul]

/-- Continuous linear operators agree when their actions on the actual basis agree. -/
lemma continuousLinearMap_ext (b : HilbertBasis ι 𝕜 H) (A B : H →L[𝕜] H)
    (he : ∀ i, A (b i) = B (b i)) : A = B := by
  ext x
  have hA : HasSum (fun i => b.repr x i • B (b i)) (A x) := by
    simpa only [map_smul,he] using (b.hasSum_repr x).mapL A
  have hB : HasSum (fun i => b.repr x i • B (b i)) (B x) := by
    simpa only [map_smul] using (b.hasSum_repr x).mapL B
  exact hA.unique hB

lemma diagonalMultiplier_symmetric (b : HilbertBasis ι 𝕜 H)
    (w : lp (fun _ : ι => 𝕜) ∞) (hw : ∀ i, (starRingEnd 𝕜) (w i) = w i) :
    (b.diagonalMultiplier w).IsSymmetric := by
  intro x y
  change ⟪b.diagonalMultiplier w x,y⟫_𝕜 = ⟪x,b.diagonalMultiplier w y⟫_𝕜
  rw [← b.repr.inner_map_map (b.diagonalMultiplier w x) y,
    ← b.repr.inner_map_map x (b.diagonalMultiplier w y),lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [diagonalMultiplier_repr,diagonalMultiplier_repr]
  change ⟪w i • b.repr x i,b.repr y i⟫_𝕜 = ⟪b.repr x i,w i • b.repr y i⟫_𝕜
  rw [inner_smul_left,inner_smul_right,hw]

/-- Nonnegative real diagonal weights give a positive operator in either field. -/
lemma diagonalMultiplier_positive (b : HilbertBasis ι 𝕜 H) (w : lp (fun _ : ι => 𝕜) ∞)
    (r : ι → ℝ) (hw : ∀ i, w i = (r i : 𝕜)) (hr : ∀ i, 0 ≤ r i) :
    (b.diagonalMultiplier w).IsPositive := by
  have hstar (i : ι) : (starRingEnd 𝕜) (w i) = w i := by
    rw [hw]
    exact RCLike.conj_ofReal _
  refine ⟨b.diagonalMultiplier_symmetric w hstar,?_⟩
  intro x
  have ht := (lp.hasSum_inner (b.repr (b.diagonalMultiplier w x)) (b.repr x)).mapL
    (RCLike.reCLM : 𝕜 →L[ℝ] ℝ)
  have hterm (i : ι) : 0 ≤ RCLike.re ⟪b.repr (b.diagonalMultiplier w x) i,b.repr x i⟫_𝕜 := by
    rw [diagonalMultiplier_repr,hw]
    change 0 ≤ RCLike.re ⟪(r i : 𝕜) • b.repr x i,b.repr x i⟫_𝕜
    rw [inner_smul_left,RCLike.conj_ofReal,inner_self_eq_norm_sq_to_K]
    simpa only [← RCLike.ofReal_pow,← RCLike.ofReal_mul,RCLike.ofReal_re] using mul_nonneg (hr i) (sq_nonneg ‖b.repr x i‖)
  have hh : 0 ≤ ∑' i, (RCLike.reCLM : 𝕜 →L[ℝ] ℝ)
      ⟪b.repr (b.diagonalMultiplier w x) i,b.repr x i⟫_𝕜 := tsum_nonneg hterm
  rw [ht.tsum_eq,b.repr.inner_map_map] at hh
  exact hh

end HilbertBasis
namespace Spatial.Analysis
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

/-- Only the already defined real K is complexified; the physical V map stays real-linear. -/
def complexResponseOperator : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  realFieldOperatorComplexification responseOperator

lemma complexResponseOperator_positive : complexResponseOperator.IsPositive :=
  realFieldOperatorComplexification_positive _ responseOperator_traceEstimate.2.1

/-- The internal eigenfrequencies ν_j of the source, indexed from zero. -/
def pekarInternalModeFrequency (n : ℕ) : ℝ := Real.sqrt (1-internalResponseEigenvalue n)

lemma pekarInternalModeFrequency_pos (n : ℕ) : 0 < pekarInternalModeFrequency n :=
  Real.sqrt_pos.mpr (sub_pos.mpr (internalResponseEigenvalue_lt_one n))

lemma pekarInternalModeFrequency_sq (n : ℕ) :
    pekarInternalModeFrequency n ^ 2 = 1-internalResponseEigenvalue n :=
  Real.sq_sqrt (sub_nonneg.mpr (internalResponseEigenvalue_lt_one n).le)

lemma pekarInternalModeFrequency_lt_one (n : ℕ) : pekarInternalModeFrequency n < 1 := by
  have hp := pekarInternalModeFrequency_pos n
  have hs := pekarInternalModeFrequency_sq n
  have hk := internalResponseEigenvalue_pos n
  nlinarith

lemma pekarInternalModeFrequency_monotone : Monotone pekarInternalModeFrequency := by
  intro i j hij
  exact Real.sqrt_le_sqrt (sub_le_sub_left (internalResponseEigenvalue_antitone hij) 1)

lemma pekarInternalModeFrequency_tendsto_one : Tendsto pekarInternalModeFrequency atTop (nhds 1) := by
  have hk : Tendsto (fun n => (1 : ℝ)-internalResponseEigenvalue n) atTop (nhds 1) := by
    simpa only [sub_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub
        internalResponseEigenvalue_tendsto_zero)
  have ht := (Real.continuous_sqrt.tendsto 1).comp hk
  change Tendsto (fun n => Real.sqrt (1-internalResponseEigenvalue n)) atTop (nhds 1)
  simpa only [Function.comp_def,Real.sqrt_one] using ht

lemma pekarInternalModeFrequency_defect_bound (n : ℕ) :
    0 ≤ 1-pekarInternalModeFrequency n ∧
      1-pekarInternalModeFrequency n ≤ internalResponseEigenvalue n := by
  have hp := pekarInternalModeFrequency_pos n
  have hu := pekarInternalModeFrequency_lt_one n
  have hs := pekarInternalModeFrequency_sq n
  constructor <;> nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hu.le)]

lemma pekarInternalModeFrequency_defect_summable : Summable (fun n => 1-pekarInternalModeFrequency n) :=
  Summable.of_nonneg_of_le (fun n => (pekarInternalModeFrequency_defect_bound n).1)
    (fun n => (pekarInternalModeFrequency_defect_bound n).2) internalResponseEigenvalue_summable

/-- The single real family consisting of the literal τ modes and internal basis. -/
def pekarHessianRealFamily : Fin 3 ⊕ ℕ → F :=
  Sum.elim pekarFieldTranslationMode (fun n => (internalModeBasis n).val)

lemma pekarHessianRealFamily_orthonormal : Orthonormal ℝ pekarHessianRealFamily :=
  pekarHessian_translation_internal_orthonormal

lemma pekarHessianRealFamily_total (x : F) (hx : ∀ i, ⟪pekarHessianRealFamily i,x⟫_ℝ = 0) : x = 0 :=
  pekarHessian_translation_internal_total x (fun j => hx (Sum.inl j)) (fun n => hx (Sum.inr n))

/-- Exact combined real Hilbert basis, with source translations first. -/
def pekarHessianRealBasis : HilbertBasis (Fin 3 ⊕ ℕ) ℝ F :=
  HilbertBasis.mkOfOrthogonalEqBot pekarHessianRealFamily_orthonormal (by
    apply le_antisymm ?_ bot_le
    intro x hx
    change x = 0
    apply pekarHessianRealFamily_total x
    intro i
    exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨i,rfl⟩))

@[simp] lemma pekarHessianRealBasis_apply (i : Fin 3 ⊕ ℕ) :
    pekarHessianRealBasis i = pekarHessianRealFamily i :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i

/-- Its canonical complex inclusion on the original OnePhonon carrier. -/
def pekarHessianComplexFamily (i : Fin 3 ⊕ ℕ) : Spatial.OnePhonon :=
  hessianRealFieldInclusion (pekarHessianRealFamily i)

lemma pekarHessianComplexFamily_orthonormal : Orthonormal ℂ pekarHessianComplexFamily :=
  orthonormal_hessianRealFieldInclusion _ pekarHessianRealFamily_orthonormal

lemma pekarHessianComplexFamily_total (x : Spatial.OnePhonon)
    (hx : ∀ i, ⟪pekarHessianComplexFamily i,x⟫_ℂ = 0) : x = 0 :=
  realFieldFamily_complex_total _ pekarHessianRealFamily_total x hx

/-- The same combined source basis on complex L². -/
def pekarHessianComplexBasis : HilbertBasis (Fin 3 ⊕ ℕ) ℂ Spatial.OnePhonon :=
  HilbertBasis.mkOfOrthogonalEqBot pekarHessianComplexFamily_orthonormal (by
    apply le_antisymm ?_ bot_le
    intro x hx
    change x = 0
    apply pekarHessianComplexFamily_total x
    intro i
    exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨i,rfl⟩))

@[simp] lemma pekarHessianComplexBasis_apply (i : Fin 3 ⊕ ℕ) :
    pekarHessianComplexBasis i = pekarHessianComplexFamily i :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i

/-- Zero on translations and ν_j on the internal modes, precisely as in the source. -/
def pekarHessianRootWeight : Fin 3 ⊕ ℕ → ℝ := Sum.elim (fun _ => 0) pekarInternalModeFrequency

lemma pekarHessianRootWeight_nonneg (i : Fin 3 ⊕ ℕ) : 0 ≤ pekarHessianRootWeight i := by
  rcases i with j|n
  · exact le_rfl
  · exact (pekarInternalModeFrequency_pos n).le

lemma pekarHessianRootWeight_le_one (i : Fin 3 ⊕ ℕ) : pekarHessianRootWeight i ≤ 1 := by
  rcases i with j|n
  · exact zero_le_one
  · exact (pekarInternalModeFrequency_lt_one n).le

/-- The bounded sequence is the existing mathlib ℓ∞ object, in either scalar field. -/
def pekarHessianRootWeights (𝕜 : Type*) [RCLike 𝕜] : lp (fun _ : Fin 3 ⊕ ℕ => 𝕜) ∞ :=
  ⟨fun i => (pekarHessianRootWeight i : 𝕜),memℓp_infty ⟨1,by
    rintro _ ⟨i,rfl⟩
    change ‖(pekarHessianRootWeight i : 𝕜)‖ ≤ 1
    rw [RCLike.norm_ofReal,abs_of_nonneg (pekarHessianRootWeight_nonneg i)]
    exact pekarHessianRootWeight_le_one i⟩⟩

/-- The source real diagonal square root, on the original field space. -/
def pekarRealHessianSquareRoot : F →L[ℝ] F :=
  pekarHessianRealBasis.diagonalMultiplier (pekarHessianRootWeights ℝ)

/-- The identical diagonal square root on the original complex field space. -/
def pekarComplexHessianSquareRoot : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  pekarHessianComplexBasis.diagonalMultiplier (pekarHessianRootWeights ℂ)

lemma pekarHessianRootWeights_norm_le (𝕜 : Type*) [RCLike 𝕜] : ‖pekarHessianRootWeights 𝕜‖ ≤ 1 := by
  apply lp.norm_le_of_forall_le (by norm_num)
  intro i
  change ‖(pekarHessianRootWeight i : 𝕜)‖ ≤ 1
  rw [RCLike.norm_ofReal,abs_of_nonneg (pekarHessianRootWeight_nonneg i)]
  exact pekarHessianRootWeight_le_one i

lemma pekarRealHessianSquareRoot_basis (i : Fin 3 ⊕ ℕ) :
    pekarRealHessianSquareRoot (pekarHessianRealBasis i) =
      pekarHessianRootWeight i • pekarHessianRealBasis i :=
  pekarHessianRealBasis.diagonalMultiplier_basis (pekarHessianRootWeights ℝ) i

lemma pekarComplexHessianSquareRoot_basis (i : Fin 3 ⊕ ℕ) :
    pekarComplexHessianSquareRoot (pekarHessianComplexBasis i) =
      (pekarHessianRootWeight i : ℂ) • pekarHessianComplexBasis i :=
  pekarHessianComplexBasis.diagonalMultiplier_basis (pekarHessianRootWeights ℂ) i

lemma pekarRealHessianSquareRoot_norm_le_one : ‖pekarRealHessianSquareRoot‖ ≤ 1 :=
  (pekarHessianRealBasis.diagonalMultiplier_norm_le _).trans (pekarHessianRootWeights_norm_le ℝ)

lemma pekarComplexHessianSquareRoot_norm_le_one : ‖pekarComplexHessianSquareRoot‖ ≤ 1 :=
  (pekarHessianComplexBasis.diagonalMultiplier_norm_le _).trans (pekarHessianRootWeights_norm_le ℂ)

/-- All original K eigenvalues, translations included. -/
def responseEigenvalueWeight : Fin 3 ⊕ ℕ → ℝ := Sum.elim (fun _ => 1) internalResponseEigenvalue

lemma responseOperator_realBasis (i : Fin 3 ⊕ ℕ) :
    responseOperator (pekarHessianRealBasis i) = responseEigenvalueWeight i • pekarHessianRealBasis i := by
  rcases i with j|n
  · simpa only [pekarHessianRealBasis_apply,pekarHessianRealFamily,responseEigenvalueWeight,
      Sum.elim_inl,one_smul] using pekarFieldTranslationMode_eigenvector j
  · simpa only [pekarHessianRealBasis_apply,pekarHessianRealFamily,responseEigenvalueWeight,
      Sum.elim_inr] using internalModeBasis_eigenvector n

/-- The eigenvalue of H = 1 − K is 1 − κ for a response eigenvalue κ. -/
theorem hessian_realBasis (i : Fin 3 ⊕ ℕ) :
    hessian (pekarHessianRealBasis i) =
      (1 - responseEigenvalueWeight i) • pekarHessianRealBasis i := by
  rw [hessian_apply, responseOperator_realBasis, sub_smul, one_smul]

lemma complexResponseOperator_basis (i : Fin 3 ⊕ ℕ) :
    complexResponseOperator (pekarHessianComplexBasis i) =
      (responseEigenvalueWeight i : ℂ) • pekarHessianComplexBasis i := by
  simp only [pekarHessianComplexBasis_apply,pekarHessianComplexFamily,complexResponseOperator,
    realFieldOperatorComplexification_inclusion]
  have he := responseOperator_realBasis i
  simp only [pekarHessianRealBasis_apply] at he
  rw [he]
  exact hessianRealFieldInclusion.map_smul _ _

lemma pekarHessianRootWeight_sq (i : Fin 3 ⊕ ℕ) :
    pekarHessianRootWeight i ^ 2 = 1-responseEigenvalueWeight i := by
  rcases i with j|n
  · norm_num [pekarHessianRootWeight,responseEigenvalueWeight]
  · exact pekarInternalModeFrequency_sq n

/-- The real diagonal construction squares to the original I−K. -/
theorem pekarRealHessianSquareRoot_sq :
    pekarRealHessianSquareRoot.comp pekarRealHessianSquareRoot = hessian := by
  apply pekarHessianRealBasis.continuousLinearMap_ext
  intro i
  rw [ContinuousLinearMap.comp_apply, pekarRealHessianSquareRoot_basis, map_smul,
    pekarRealHessianSquareRoot_basis, smul_smul, ← pow_two, pekarHessianRootWeight_sq,
    hessian_realBasis]

/-- The same operator identity on the actual complex field. -/
theorem pekarComplexHessianSquareRoot_sq :
    pekarComplexHessianSquareRoot.comp pekarComplexHessianSquareRoot =
      ContinuousLinearMap.id ℂ Spatial.OnePhonon - complexResponseOperator := by
  apply pekarHessianComplexBasis.continuousLinearMap_ext
  intro i
  simp only [ContinuousLinearMap.comp_apply,pekarComplexHessianSquareRoot_basis,map_smul,smul_smul,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,complexResponseOperator_basis]
  have he : (pekarHessianRootWeight i : ℂ) ^ 2 = 1-(responseEigenvalueWeight i : ℂ) := by
    exact_mod_cast pekarHessianRootWeight_sq i
  rw [← pow_two,he,sub_smul,one_smul]

lemma pekarRealHessianSquareRoot_positive : pekarRealHessianSquareRoot.IsPositive :=
  pekarHessianRealBasis.diagonalMultiplier_positive (pekarHessianRootWeights ℝ)
    pekarHessianRootWeight (fun _ => rfl) pekarHessianRootWeight_nonneg

lemma pekarComplexHessianSquareRoot_positive : pekarComplexHessianSquareRoot.IsPositive :=
  pekarHessianComplexBasis.diagonalMultiplier_positive (pekarHessianRootWeights ℂ)
    pekarHessianRootWeight (fun _ => rfl) pekarHessianRootWeight_nonneg

/-- The blueprint's elementary uniqueness step on one basis vector. -/
private lemma positive_squareRoot_eigenvector {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (T : H →L[𝕜] H) (hT : T.IsPositive)
    (a : ℝ) (ha : 0 ≤ a) (u : H) (hsq : T (T u) = ((a ^ 2 : ℝ) : 𝕜) • u) :
    T u = (a : 𝕜) • u := by
  by_cases hz : a = 0
  · have hi : ⟪T u,T u⟫_𝕜 = ⟪u,T (T u)⟫_𝕜 := hT.isSymmetric u (T u)
    rw [hsq,hz,zero_pow (by decide : 2 ≠ 0),RCLike.ofReal_zero,zero_smul,inner_zero_right] at hi
    have ht : T u = 0 := inner_self_eq_zero.mp hi
    simpa only [hz,RCLike.ofReal_zero,zero_smul] using ht
  · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
    let y := T u-(a : 𝕜) • u
    have hy : T y+(a : 𝕜) • y = 0 := by
      simp only [y,map_sub,map_smul,smul_sub,smul_smul]
      rw [hsq,← pow_two,← RCLike.ofReal_pow]
      abel
    have hp := congrArg (fun z : H => RCLike.re ⟪y,z⟫_𝕜) hy
    have hp' : RCLike.re ⟪y,T y⟫_𝕜 + a*‖y‖ ^ 2 = 0 := by
      simpa only [inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
        map_add,RCLike.re_ofReal_mul,← RCLike.ofReal_pow,RCLike.ofReal_re,inner_zero_right,RCLike.zero_re] using hp
    have hn := hT.re_inner_nonneg_right y
    have hy0 : y = 0 := by
      by_contra hne
      have hpos := mul_pos ha' (sq_pos_of_pos (norm_pos_iff.mpr hne))
      linarith
    exact sub_eq_zero.mp hy0

/-- Unique positive square root on the original complex field. -/
theorem pekarComplexHessianSquareRoot_unique
    (T : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon) (hT : T.IsPositive)
    (hTsq : T.comp T = ContinuousLinearMap.id ℂ Spatial.OnePhonon - complexResponseOperator) :
    T = pekarComplexHessianSquareRoot := by
  apply pekarHessianComplexBasis.continuousLinearMap_ext
  intro i
  rw [pekarComplexHessianSquareRoot_basis]
  have hsq : T (T (pekarHessianComplexBasis i)) =
      ((pekarHessianRootWeight i ^ 2 : ℝ) : ℂ) • pekarHessianComplexBasis i := by
    have he := congrArg (fun B : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon => B (pekarHessianComplexBasis i)) hTsq
    change T (T (pekarHessianComplexBasis i)) =
      pekarHessianComplexBasis i-complexResponseOperator (pekarHessianComplexBasis i) at he
    rw [complexResponseOperator_basis] at he
    rw [pekarHessianRootWeight_sq]
    calc
      _ = pekarHessianComplexBasis i - (responseEigenvalueWeight i : ℂ) • pekarHessianComplexBasis i := he
      _ = _ := by rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
  exact positive_squareRoot_eigenvector (𝕜 := ℂ) T hT _
    (pekarHessianRootWeight_nonneg i) _ hsq

private lemma complexification_comp (A B : F →L[ℝ] F) :
    realFieldOperatorComplexification (A.comp B) =
      (realFieldOperatorComplexification A).comp (realFieldOperatorComplexification B) := by
  apply ContinuousLinearMap.ext
  intro f
  rw [ContinuousLinearMap.comp_apply,realFieldOperatorComplexification_apply,
    realFieldOperatorComplexification_apply,realFieldOperatorComplexification_realPart,
    realFieldOperatorComplexification_imaginaryPart]
  rfl

private lemma complexification_sub (A B : F →L[ℝ] F) :
    realFieldOperatorComplexification (A-B) =
      realFieldOperatorComplexification A - realFieldOperatorComplexification B := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [realFieldOperatorComplexification_apply,ContinuousLinearMap.sub_apply,map_sub,smul_sub]
  abel

private lemma complexification_id :
    realFieldOperatorComplexification (ContinuousLinearMap.id ℝ F) = ContinuousLinearMap.id ℂ Spatial.OnePhonon := by
  apply ContinuousLinearMap.ext
  intro f
  rw [realFieldOperatorComplexification_apply]
  exact (complexField_decomposition f).symm

lemma pekarRealHessianSquareRoot_complexification :
    realFieldOperatorComplexification pekarRealHessianSquareRoot = pekarComplexHessianSquareRoot := by
  apply pekarHessianComplexBasis.continuousLinearMap_ext
  intro i
  have hr := pekarRealHessianSquareRoot_basis i
  rw [pekarHessianRealBasis_apply] at hr
  have hc := pekarComplexHessianSquareRoot_basis i
  simp only [pekarHessianComplexBasis_apply,pekarHessianComplexFamily] at hc ⊢
  rw [realFieldOperatorComplexification_inclusion,hr]
  exact (hessianRealFieldInclusion.map_smul _ _).trans hc.symm

/-- Real uniqueness follows by the proved complexification, without assuming
a real CFC instance or an additional domain/spectral input. -/
theorem pekarRealHessianSquareRoot_unique (T : F →L[ℝ] F) (hT : T.IsPositive)
    (hTsq : T.comp T = ContinuousLinearMap.id ℝ F - responseOperator) :
    T = pekarRealHessianSquareRoot := by
  have hsq : (realFieldOperatorComplexification T).comp (realFieldOperatorComplexification T) =
      ContinuousLinearMap.id ℂ Spatial.OnePhonon - complexResponseOperator := by
    rw [← complexification_comp,hTsq,complexification_sub,complexification_id]
    rfl
  have he := pekarComplexHessianSquareRoot_unique (realFieldOperatorComplexification T)
    (realFieldOperatorComplexification_positive T hT) hsq
  rw [← pekarRealHessianSquareRoot_complexification] at he
  apply ContinuousLinearMap.ext
  intro u
  have h := congrArg (fun B : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon =>
    complexFieldRealPart (B (hessianRealFieldInclusion u))) he
  simpa only [realFieldOperatorComplexification_inclusion,complexFieldRealPart_inclusion] using h

end Spatial.Analysis
