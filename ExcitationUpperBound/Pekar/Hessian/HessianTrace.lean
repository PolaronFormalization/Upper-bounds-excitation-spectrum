import ExcitationUpperBound.Pekar.Hessian.HessianSquareRoot

/-! The source positive trace supremum and its diagonal evaluation. The same
finite-family Bessel argument treats real and complex fields. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

namespace ContinuousLinearMap
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The blueprint's positive trace: supremum over literal finite orthonormal
families. On the original real field this is the existing responsePositiveTrace. -/
def positiveTrace (D : H →L[𝕜] H) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (f : Fin n → H) (_hf : Orthonormal 𝕜 f),
    ENNReal.ofReal (∑ j, RCLike.re ⟪f j,D (f j)⟫_𝕜)

lemma positiveTrace_family_le (D : H →L[𝕜] H) {n : ℕ}
    (f : Fin n → H) (hf : Orthonormal 𝕜 f) :
    ENNReal.ofReal (∑ j, RCLike.re ⟪f j,D (f j)⟫_𝕜) ≤ D.positiveTrace :=
  le_iSup_of_le n (le_iSup_of_le f (le_iSup_of_le hf le_rfl))

end ContinuousLinearMap
namespace HilbertBasis
variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

lemma diagonalMultiplier_quadratic_hasSum (b : HilbertBasis ι 𝕜 H)
    (w : lp (fun _ : ι => 𝕜) ∞) (r : ι → ℝ) (hw : ∀ i, w i = (r i : 𝕜)) (x : H) :
    HasSum (fun i => r i * ‖b.repr x i‖ ^ 2) (RCLike.re ⟪x,b.diagonalMultiplier w x⟫_𝕜) := by
  have ht := (lp.hasSum_inner (b.repr x) (b.repr (b.diagonalMultiplier w x))).mapL
    (RCLike.reCLM : 𝕜 →L[ℝ] ℝ)
  have hterm (i : ι) :
      (RCLike.reCLM : 𝕜 →L[ℝ] ℝ) ⟪b.repr x i,b.repr (b.diagonalMultiplier w x) i⟫_𝕜 =
        r i * ‖b.repr x i‖ ^ 2 := by
    rw [diagonalMultiplier_repr,hw]
    change RCLike.re ⟪b.repr x i,(r i : 𝕜) • b.repr x i⟫_𝕜 = _
    rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp only [← RCLike.ofReal_pow,← RCLike.ofReal_mul,RCLike.ofReal_re]
  simp_rw [hterm] at ht
  with_unfolding_all simpa only [b.repr.inner_map_map,RCLike.reCLM_apply] using ht

/-- Source finite-family Bessel bound, with the actual diagonal sum. -/
lemma diagonalMultiplier_finite_trace_le (b : HilbertBasis ι 𝕜 H)
    (w : lp (fun _ : ι => 𝕜) ∞) (r : ι → ℝ) (hw : ∀ i, w i = (r i : 𝕜))
    (hr : ∀ i, 0 ≤ r i) (hs : Summable r) {n : ℕ} (f : Fin n → H)
    (hf : Orthonormal 𝕜 f) :
    (∑ j, RCLike.re ⟪f j,b.diagonalMultiplier w (f j)⟫_𝕜) ≤ ∑' i,r i := by
  classical
  have ht : HasSum (fun i => ∑ j : Fin n, r i * ‖b.repr (f j) i‖ ^ 2)
      (∑ j : Fin n, RCLike.re ⟪f j,b.diagonalMultiplier w (f j)⟫_𝕜) :=
    hasSum_sum (fun j _ => b.diagonalMultiplier_quadratic_hasSum w r hw (f j))
  have ht' : HasSum (fun i => r i * ∑ j : Fin n, ‖b.repr (f j) i‖ ^ 2)
      (∑ j : Fin n, RCLike.re ⟪f j,b.diagonalMultiplier w (f j)⟫_𝕜) := by
    simpa only [Finset.mul_sum] using ht
  have hb (i : ι) : (∑ j : Fin n, ‖b.repr (f j) i‖ ^ 2) ≤ 1 := by
    have h := hf.sum_inner_products_le (x := b i) (s := Finset.univ)
    simpa only [b.repr_apply_apply,norm_inner_symm,b.orthonormal.norm_eq_one,one_pow] using h
  have hle := Summable.tsum_le_tsum
    (fun i => (mul_le_mul_of_nonneg_left (hb i) (hr i)).trans_eq (mul_one _)) ht'.summable hs
  rwa [ht'.tsum_eq] at hle

lemma diagonalMultiplier_positiveTrace_le (b : HilbertBasis ι 𝕜 H)
    (w : lp (fun _ : ι => 𝕜) ∞) (r : ι → ℝ) (hw : ∀ i, w i = (r i : 𝕜))
    (hr : ∀ i, 0 ≤ r i) (hs : Summable r) :
    (b.diagonalMultiplier w).positiveTrace ≤ ENNReal.ofReal (∑' i,r i) := by
  refine iSup_le fun n => iSup_le fun f => iSup_le fun hf => ?_
  exact ENNReal.ofReal_le_ofReal (b.diagonalMultiplier_finite_trace_le w r hw hr hs f hf)

lemma diagonalMultiplier_basis_quadratic (b : HilbertBasis ι 𝕜 H)
    (w : lp (fun _ : ι => 𝕜) ∞) (r : ι → ℝ) (hw : ∀ i, w i = (r i : 𝕜)) (i : ι) :
    RCLike.re ⟪b i,b.diagonalMultiplier w (b i)⟫_𝕜 = r i := by
  rw [diagonalMultiplier_basis,hw,inner_smul_right,inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one]
  simp

/-- The finite-family supremum equals the summable positive diagonal;
no pre-existing trace ideal or assumed basis-independence is used. -/
theorem diagonalMultiplier_positiveTrace (b : HilbertBasis ι 𝕜 H)
    (w : lp (fun _ : ι => 𝕜) ∞) (r : ι → ℝ) (hw : ∀ i, w i = (r i : 𝕜))
    (hr : ∀ i, 0 ≤ r i) (hs : Summable r) :
    (b.diagonalMultiplier w).positiveTrace = ENNReal.ofReal (∑' i,r i) := by
  classical
  let D := b.diagonalMultiplier w
  have hu : D.positiveTrace ≤ ENNReal.ofReal (∑' i,r i) :=
    b.diagonalMultiplier_positiveTrace_le w r hw hr hs
  have hfinite : D.positiveTrace ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have hpartial (s : Finset ι) : (∑ i ∈ s,r i) ≤ D.positiveTrace.toReal := by
    let q := (Fintype.equivFin s).symm
    let e : Fin (Fintype.card s) → H := fun j => b (q j).val
    have he : Orthonormal 𝕜 e := b.orthonormal.comp _ (Subtype.val_injective.comp q.injective)
    have hp := D.positiveTrace_family_le e he
    have hd (j : Fin (Fintype.card s)) : RCLike.re ⟪e j,D (e j)⟫_𝕜 = r (q j).val :=
      b.diagonalMultiplier_basis_quadratic w r hw (q j).val
    simp_rw [hd] at hp
    rw [q.sum_comp (fun i : s => r i.val),Finset.sum_coe_sort] at hp
    have hreal := ENNReal.toReal_mono hfinite hp
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => hr i))] at hreal
  have hsum : (∑' i,r i) ≤ D.positiveTrace.toReal := by
    by_contra hn
    have hev := (tendsto_order.mp hs.hasSum).1 D.positiveTrace.toReal (lt_of_not_ge hn)
    obtain ⟨s,hs'⟩ := hev.exists
    exact hs'.not_ge (hpartial s)
  apply le_antisymm hu
  have hl := ENNReal.ofReal_le_ofReal hsum
  rwa [ENNReal.ofReal_toReal hfinite] at hl

end HilbertBasis
namespace Spatial.Analysis
lemma positiveTrace_eq_responsePositiveTrace
    (A : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3) →L[ℝ]
      Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :
    A.positiveTrace = responsePositiveTrace A := rfl
private lemma eigenWeight_nonneg (i : Fin 3 ⊕ ℕ) : 0 ≤ responseEigenvalueWeight i := by
  rcases i with j|n
  · exact zero_le_one
  · exact (internalResponseEigenvalue_pos n).le

private lemma eigenWeight_le_one (i : Fin 3 ⊕ ℕ) : responseEigenvalueWeight i ≤ 1 := by
  rcases i with j|n
  · exact le_rfl
  · exact (internalResponseEigenvalue_lt_one n).le

/-- The full positive K diagonal, with three literal unit eigenvalues. -/
def responseEigenvalueWeights (𝕜 : Type*) [RCLike 𝕜] : lp (fun _ : Fin 3 ⊕ ℕ => 𝕜) ∞ :=
  ⟨fun i => (responseEigenvalueWeight i : 𝕜),memℓp_infty ⟨1,by
    rintro _ ⟨i,rfl⟩
    change ‖(responseEigenvalueWeight i : 𝕜)‖ ≤ 1
    rw [RCLike.norm_ofReal,abs_of_nonneg (eigenWeight_nonneg i)]
    exact eigenWeight_le_one i⟩⟩

/-- The positive I−S diagonal, including the three translation contributions. -/
def pekarHessianDefectWeight (i : Fin 3 ⊕ ℕ) : ℝ := 1-pekarHessianRootWeight i

private lemma defectWeight_nonneg (i : Fin 3 ⊕ ℕ) : 0 ≤ pekarHessianDefectWeight i :=
  sub_nonneg.mpr (pekarHessianRootWeight_le_one i)

private lemma defectWeight_le_one (i : Fin 3 ⊕ ℕ) : pekarHessianDefectWeight i ≤ 1 := by
  unfold pekarHessianDefectWeight
  linarith [pekarHessianRootWeight_nonneg i]

def pekarHessianDefectWeights (𝕜 : Type*) [RCLike 𝕜] : lp (fun _ : Fin 3 ⊕ ℕ => 𝕜) ∞ :=
  ⟨fun i => (pekarHessianDefectWeight i : 𝕜),memℓp_infty ⟨1,by
    rintro _ ⟨i,rfl⟩
    change ‖(pekarHessianDefectWeight i : 𝕜)‖ ≤ 1
    rw [RCLike.norm_ofReal,abs_of_nonneg (defectWeight_nonneg i)]
    exact defectWeight_le_one i⟩⟩

private lemma translation_unit_hasSum : HasSum (fun _ : Fin 3 => (1 : ℝ)) 3 := by
  convert hasSum_fintype (fun _ : Fin 3 => (1 : ℝ)) using 1 <;> norm_num

lemma responseEigenvalueWeight_hasSum :
    HasSum responseEigenvalueWeight (3+∑' n,internalResponseEigenvalue n) := by
  apply HasSum.sum
  · simpa only [Function.comp_def,responseEigenvalueWeight,Sum.elim_inl] using translation_unit_hasSum
  · simpa only [Function.comp_def,responseEigenvalueWeight,Sum.elim_inr] using
      internalResponseEigenvalue_summable.hasSum

lemma pekarHessianDefectWeight_hasSum :
    HasSum pekarHessianDefectWeight (3+∑' n,(1-pekarInternalModeFrequency n)) := by
  apply HasSum.sum
  · simpa only [Function.comp_def,pekarHessianDefectWeight,pekarHessianRootWeight,Sum.elim_inl,sub_zero] using
      translation_unit_hasSum
  · simpa only [Function.comp_def,pekarHessianDefectWeight,pekarHessianRootWeight,Sum.elim_inr] using
      pekarInternalModeFrequency_defect_summable.hasSum

lemma responseOperator_diagonal_operator :
    responseOperator = pekarHessianRealBasis.diagonalMultiplier (responseEigenvalueWeights ℝ) := by
  apply pekarHessianRealBasis.continuousLinearMap_ext
  intro i
  rw [HilbertBasis.diagonalMultiplier_basis]
  exact responseOperator_realBasis i

lemma complexResponseOperator_diagonal :
    complexResponseOperator = pekarHessianComplexBasis.diagonalMultiplier (responseEigenvalueWeights ℂ) := by
  apply pekarHessianComplexBasis.continuousLinearMap_ext
  intro i
  rw [HilbertBasis.diagonalMultiplier_basis]
  exact complexResponseOperator_basis i

lemma pekarRealHessianDefect_diagonal :
    ContinuousLinearMap.id ℝ _-pekarRealHessianSquareRoot =
      pekarHessianRealBasis.diagonalMultiplier (pekarHessianDefectWeights ℝ) := by
  apply pekarHessianRealBasis.continuousLinearMap_ext
  intro i
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
    pekarRealHessianSquareRoot_basis,HilbertBasis.diagonalMultiplier_basis]
  change _ = (1-pekarHessianRootWeight i) • pekarHessianRealBasis i
  rw [sub_smul,one_smul]

lemma pekarComplexHessianDefect_diagonal :
    ContinuousLinearMap.id ℂ _-pekarComplexHessianSquareRoot =
      pekarHessianComplexBasis.diagonalMultiplier (pekarHessianDefectWeights ℂ) := by
  apply pekarHessianComplexBasis.continuousLinearMap_ext
  intro i
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
    pekarComplexHessianSquareRoot_basis,HilbertBasis.diagonalMultiplier_basis]
  change _ = ((1-pekarHessianRootWeight i : ℝ) : ℂ) • pekarHessianComplexBasis i
  rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]

theorem responseOperator_positiveTrace :
    responsePositiveTrace responseOperator = ENNReal.ofReal (3+∑' n,internalResponseEigenvalue n) := by
  change responseOperator.positiveTrace = _
  rw [responseOperator_diagonal_operator,
    pekarHessianRealBasis.diagonalMultiplier_positiveTrace (responseEigenvalueWeights ℝ)
      responseEigenvalueWeight (fun _ => rfl) eigenWeight_nonneg
      responseEigenvalueWeight_hasSum.summable,responseEigenvalueWeight_hasSum.tsum_eq]

theorem complexResponseOperator_positiveTrace :
    complexResponseOperator.positiveTrace = ENNReal.ofReal (3+∑' n,internalResponseEigenvalue n) := by
  rw [complexResponseOperator_diagonal,
    pekarHessianComplexBasis.diagonalMultiplier_positiveTrace (responseEigenvalueWeights ℂ)
      responseEigenvalueWeight (fun _ => rfl) eigenWeight_nonneg
      responseEigenvalueWeight_hasSum.summable,responseEigenvalueWeight_hasSum.tsum_eq]

lemma pekarRealHessianDefect_positive : (ContinuousLinearMap.id ℝ _-pekarRealHessianSquareRoot).IsPositive := by
  rw [pekarRealHessianDefect_diagonal]
  exact pekarHessianRealBasis.diagonalMultiplier_positive (pekarHessianDefectWeights ℝ)
    pekarHessianDefectWeight (fun _ => rfl) defectWeight_nonneg

lemma pekarComplexHessianDefect_positive : (ContinuousLinearMap.id ℂ _-pekarComplexHessianSquareRoot).IsPositive := by
  rw [pekarComplexHessianDefect_diagonal]
  exact pekarHessianComplexBasis.diagonalMultiplier_positive (pekarHessianDefectWeights ℂ)
    pekarHessianDefectWeight (fun _ => rfl) defectWeight_nonneg

theorem pekarRealHessianDefect_positiveTrace :
    (ContinuousLinearMap.id ℝ _-pekarRealHessianSquareRoot).positiveTrace =
      ENNReal.ofReal (3+∑' n,(1-pekarInternalModeFrequency n)) := by
  rw [pekarRealHessianDefect_diagonal,
    pekarHessianRealBasis.diagonalMultiplier_positiveTrace (pekarHessianDefectWeights ℝ)
      pekarHessianDefectWeight (fun _ => rfl) defectWeight_nonneg
      pekarHessianDefectWeight_hasSum.summable,pekarHessianDefectWeight_hasSum.tsum_eq]

theorem pekarComplexHessianDefect_positiveTrace :
    (ContinuousLinearMap.id ℂ _-pekarComplexHessianSquareRoot).positiveTrace =
      ENNReal.ofReal (3+∑' n,(1-pekarInternalModeFrequency n)) := by
  rw [pekarComplexHessianDefect_diagonal,
    pekarHessianComplexBasis.diagonalMultiplier_positiveTrace (pekarHessianDefectWeights ℂ)
      pekarHessianDefectWeight (fun _ => rfl) defectWeight_nonneg
      pekarHessianDefectWeight_hasSum.summable,pekarHessianDefectWeight_hasSum.tsum_eq]

lemma pekarHessianDefect_series_le :
    (∑' n,(1-pekarInternalModeFrequency n)) ≤ ∑' n,internalResponseEigenvalue n :=
  Summable.tsum_le_tsum (fun n => (pekarInternalModeFrequency_defect_bound n).2)
    pekarInternalModeFrequency_defect_summable internalResponseEigenvalue_summable

lemma pekarRealHessianDefect_trace_le :
    (ContinuousLinearMap.id ℝ _-pekarRealHessianSquareRoot).positiveTrace ≤ responsePositiveTrace responseOperator := by
  rw [pekarRealHessianDefect_positiveTrace,responseOperator_positiveTrace]
  exact ENNReal.ofReal_le_ofReal (add_le_add_right pekarHessianDefect_series_le 3)

lemma pekarComplexHessianDefect_trace_le :
    (ContinuousLinearMap.id ℂ _-pekarComplexHessianSquareRoot).positiveTrace ≤ complexResponseOperator.positiveTrace := by
  rw [pekarComplexHessianDefect_positiveTrace,complexResponseOperator_positiveTrace]
  exact ENNReal.ofReal_le_ofReal (add_le_add_right pekarHessianDefect_series_le 3)

lemma response_and_defect_traces_finite :
    responsePositiveTrace responseOperator ≠ ⊤ ∧ complexResponseOperator.positiveTrace ≠ ⊤ ∧
    (ContinuousLinearMap.id ℝ _-pekarRealHessianSquareRoot).positiveTrace ≠ ⊤ ∧
    (ContinuousLinearMap.id ℂ _-pekarComplexHessianSquareRoot).positiveTrace ≠ ⊤ := by
  simp only [responseOperator_positiveTrace,complexResponseOperator_positiveTrace,
    pekarRealHessianDefect_positiveTrace,pekarComplexHessianDefect_positiveTrace,
    ENNReal.ofReal_ne_top]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩

lemma pekarInternalModeFrequency_shift_summable : Summable (fun n => pekarInternalModeFrequency n-1) := by
  simpa only [neg_sub] using pekarInternalModeFrequency_defect_summable.neg

/-- The exact unambiguous real Bogoliubov correction of the blueprint. -/
def pekarBogoliubovCorrection : ℝ :=
  -(1/2 : ℝ) * ((ContinuousLinearMap.id ℂ _-pekarComplexHessianSquareRoot).positiveTrace).toReal

/-- Source c_Bog=−3/2+(1/2)Σ(ν_j−1), with the same three translation modes. -/
theorem pekarBogoliubovCorrection_eq_series :
    pekarBogoliubovCorrection = -3/2+(1/2 : ℝ)*∑' n,(pekarInternalModeFrequency n-1) := by
  have hn : 0 ≤ 3+∑' n,(1-pekarInternalModeFrequency n) :=
    add_nonneg (by norm_num) (tsum_nonneg (fun n => (pekarInternalModeFrequency_defect_bound n).1))
  have hf : (fun n => pekarInternalModeFrequency n-1) = (fun n => -(1-pekarInternalModeFrequency n)) := by
    funext n
    ring
  rw [pekarBogoliubovCorrection,pekarComplexHessianDefect_positiveTrace,ENNReal.toReal_ofReal hn,hf,tsum_neg]
  ring

lemma pekarBogoliubovCorrection_realTrace :
    pekarBogoliubovCorrection =
      -(1/2 : ℝ) * ((ContinuousLinearMap.id ℝ _-pekarRealHessianSquareRoot).positiveTrace).toReal := by
  rw [pekarBogoliubovCorrection,pekarComplexHessianDefect_positiveTrace,pekarRealHessianDefect_positiveTrace]

lemma pekarInternalModeFrequency_zero :
    pekarInternalModeFrequency 0 = internalHessianFrequency := rfl

lemma pekarInternalModeFrequency_ge_gap (n : ℕ) :
    internalHessianFrequency ≤ pekarInternalModeFrequency n :=
  pekarInternalModeFrequency_monotone (Nat.zero_le n)

lemma pekarRealHessianSquareRoot_translation (j : Fin 3) :
    pekarRealHessianSquareRoot (pekarFieldTranslationMode j) = 0 := by
  simpa only [pekarHessianRealBasis_apply, pekarHessianRealFamily,
    pekarHessianRootWeight, Sum.elim_inl, zero_smul] using
    pekarRealHessianSquareRoot_basis (Sum.inl j)

lemma pekarRealHessianSquareRoot_internal (n : ℕ) :
    pekarRealHessianSquareRoot (internalModeBasis n).val =
      pekarInternalModeFrequency n • (internalModeBasis n).val := by
  simpa only [pekarHessianRealBasis_apply, pekarHessianRealFamily,
    pekarHessianRootWeight, Sum.elim_inr] using
    pekarRealHessianSquareRoot_basis (Sum.inr n)

end Spatial.Analysis
