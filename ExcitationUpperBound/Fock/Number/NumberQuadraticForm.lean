import ExcitationUpperBound.Fock.WeightedFieldTruncation
import StrongCoupling.Spatial.Occupation.FiniteModeQuadraticForm
import StrongCoupling.Spatial.Operators.FormRepresentation

/-! The original number-minus-field forms and their common number-graph bounds. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Bosons
variable {L : Type*}

private def boundedGraphFormAlgebraic (B : Spatial.Analysis.BoundedForm PhononNumberFormGraph) :
    Spatial.Operators.AlgebraicForm PhononNumberFormGraph where
  toFun u := (B u).toLinearMap
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change B (u+v) w = B u w + B v w
    simp only [map_add, ContinuousLinearMap.add_apply]
  map_smul' c u := by
    apply LinearMap.ext
    intro w
    change B (c • u) w = (starRingEnd ℂ c) * B u w
    simp only [map_smulₛₗ, ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- The source number-minus-quadratic-field form on the existing complete number graph. -/
def numberQuadraticPairing (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson) (t : L → ℝ) :
    Spatial.Operators.AlgebraicForm PhononNumberFormGraph :=
  ((innerₛₗ ℂ).comp numberHalfMap.toLinearMap).compl₂ numberHalfMap.toLinearMap -
    (1/4 : ℂ) • boundedGraphFormAlgebraic (weightedFieldForm b t)

theorem numberQuadraticPairing_apply (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (u v : PhononNumberFormGraph) :
    numberQuadraticPairing b t u v = inner ℂ (numberHalfMap u) (numberHalfMap v) -
      (1/4 : ℂ) * weightedFieldForm b t u v := rfl

def numberQuadraticEnergy (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson) (t : L → ℝ)
    (u : PhononNumberFormGraph) : ℝ := ‖numberHalfMap u‖ ^ 2 - (1/4 : ℝ) * weightedFieldEnergy b t u

def truncatedNumberQuadraticEnergy (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson) (t : L → ℝ)
    (s : Finset L) (u : PhononNumberFormGraph) : ℝ :=
  ‖numberHalfMap u‖ ^ 2 - (1/4 : ℝ) * truncatedFieldEnergy b t s u

private theorem weightedFieldForm_self (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u : PhononNumberFormGraph) :
    weightedFieldForm b t u u = (weightedFieldEnergy b t u : ℂ) := by
  apply Complex.ext
  · rfl
  · have h := congrArg Complex.im (weightedFieldForm_hermitian b t ht hs u u)
    change (weightedFieldForm b t u u).im = 0
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith

/-- Exact identification with the real diagonal of the actual sesquilinear form. -/
theorem numberQuadraticPairing_self (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u : PhononNumberFormGraph) :
    numberQuadraticPairing b t u u = (numberQuadraticEnergy b t u : ℂ) := by
  have hi (x : Spatial.Bosons.BosonicFockSpace) : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [numberQuadraticPairing_apply, hi, weightedFieldForm_self b t ht hs u]
  unfold numberQuadraticEnergy
  push_cast
  ring

theorem numberQuadraticPairing_hermitian (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u v : PhononNumberFormGraph) :
    numberQuadraticPairing b t u v = star (numberQuadraticPairing b t v u) := by
  have hc : starRingEnd ℂ (1/4 : ℂ) = (1/4 : ℂ) := by
    rw [show (1/4 : ℂ) = ((1/4 : ℝ) : ℂ) by norm_num]
    exact Complex.conj_ofReal _
  simp only [numberQuadraticPairing_apply, ← starRingEnd_apply, map_sub, map_mul,
    inner_conj_symm, hc]
  rw [weightedFieldForm_hermitian b t ht hs u v]
  rfl

theorem numberQuadraticEnergy_continuous (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson) (t : L → ℝ) :
    Continuous (numberQuadraticEnergy b t) := by
  unfold numberQuadraticEnergy
  exact (numberHalfMap.continuous.norm.pow 2).sub
    ((weightedFieldEnergy_continuous b t).const_mul (1/4 : ℝ))

/-- The sharp source number-coercive lower bound. -/
theorem numberQuadraticEnergy_lower (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t)
    (c : ℝ) (hc : 0 ≤ c) (htc : ∀ j, t j ≤ c) (u : PhononNumberFormGraph) :
    (1-c) * ‖numberHalfMap u‖ ^ 2 - (1/2 : ℝ) * (∑' j, t j) *
      ‖numberDomainEmbedding (1/2) (by norm_num) u‖ ^ 2 ≤ numberQuadraticEnergy b t u := by
  have h := weightedFieldEnergy_le_number_trace b t ht hs c hc htc u
  unfold numberQuadraticEnergy
  nlinarith

/-- The finite approximants are ordered above the full form and below the original number form. -/
theorem numberQuadraticEnergy_order (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (u : PhononNumberFormGraph) :
    numberQuadraticEnergy b t u ≤ truncatedNumberQuadraticEnergy b t s u ∧
      truncatedNumberQuadraticEnergy b t s u ≤ ‖numberHalfMap u‖ ^ 2 := by
  have htail := weightedFieldEnergy_sub_trunc_nonneg b t ht hs s u
  have hf : 0 ≤ truncatedFieldEnergy b t s u :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (ht j) (sq_nonneg _))
  unfold numberQuadraticEnergy truncatedNumberQuadraticEnergy
  constructor <;> nlinarith

/-- The source trace-tail estimate with its stated (unweakened) constants. -/
theorem numberQuadraticEnergy_tail (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (u : PhononNumberFormGraph) :
    0 ≤ truncatedNumberQuadraticEnergy b t s u - numberQuadraticEnergy b t u ∧
      truncatedNumberQuadraticEnergy b t s u - numberQuadraticEnergy b t u ≤
        fieldTraceTail t s * (‖numberHalfMap u‖ ^ 2 +
          ‖numberDomainEmbedding (1/2) (by norm_num) u‖ ^ 2) := by
  have h0 := weightedFieldEnergy_sub_trunc_nonneg b t ht hs s u
  have h1 := weightedFieldEnergy_sub_trunc_le_trace b t ht hs s u
  have h2 := mul_nonneg (fieldTraceTail_nonneg t ht s)
    (sq_nonneg ‖numberDomainEmbedding (1/2) (by norm_num) u‖)
  unfold numberQuadraticEnergy truncatedNumberQuadraticEnergy
  constructor <;> nlinarith

/-- Joint graph continuity of the actual sesquilinear form. -/
theorem numberQuadraticPairing_continuous (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson) (t : L → ℝ) :
    Continuous (fun p : PhononNumberFormGraph × PhononNumberFormGraph =>
      numberQuadraticPairing b t p.1 p.2) := by
  have h : Continuous (fun p : PhononNumberFormGraph × PhononNumberFormGraph =>
      weightedFieldForm b t p.1 p.2) :=
    ((weightedFieldForm b t).continuous.comp continuous_fst).clm_apply continuous_snd
  simp only [numberQuadraticPairing_apply]
  exact ((numberHalfMap.continuous.comp continuous_fst).inner
    (numberHalfMap.continuous.comp continuous_snd)).sub (h.const_mul (1/4 : ℂ))

private theorem numberFormEmbedding_injective :
    Function.Injective (numberDomainEmbedding (1/2) (by norm_num)) :=
  (Spatial.Bosons.numberWeightedGraph Spatial.Bosons.Sector (1/2) (by norm_num)).embedding_injective.comp
    (Spatial.Bosons.numberDomainIsometry Spatial.Bosons.Sector (1/2) (by norm_num)).injective

private theorem numberFormEmbedding_dense :
    DenseRange (numberDomainEmbedding (1/2) (by norm_num)) :=
  (Spatial.Bosons.numberWeightedGraph Spatial.Bosons.Sector (1/2) (by norm_num)).embedding_dense.comp
    (Spatial.Bosons.numberDomainIsometry Spatial.Bosons.Sector (1/2) (by norm_num)).surjective.denseRange
    (Spatial.Bosons.numberWeightedGraph Spatial.Bosons.Sector (1/2) (by norm_num)).embedding.continuous

private theorem numberFormEmbedding_range :
    Set.range (numberDomainEmbedding (1/2) (by norm_num)) =
      ((Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain : Set Spatial.Bosons.BosonicFockSpace) := by
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    exact (numberHalfWeightedInput u).property
  · intro hv
    exact ⟨numberHalfGraphInput ⟨v,hv⟩, numberHalfGraphInput_embedding ⟨v,hv⟩⟩

/-- The shifted form norm is equivalent to the existing complete number-graph norm. -/
theorem numberQuadraticEnergy_shift_bounds (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t)
    (c : ℝ) (hc : 0 ≤ c) (htc : ∀ j, t j ≤ c) (u : PhononNumberFormGraph) :
    (1-c) * ‖u‖ ^ 2 ≤ numberQuadraticEnergy b t u +
      ((1/2 : ℝ) * (∑' j, t j) + 1) * ‖numberDomainEmbedding (1/2) (by norm_num) u‖ ^ 2 ∧
    numberQuadraticEnergy b t u + ((1/2 : ℝ) * (∑' j, t j) + 1) *
      ‖numberDomainEmbedding (1/2) (by norm_num) u‖ ^ 2 ≤
      ((1/2 : ℝ) * (∑' j, t j) + 1) * ‖u‖ ^ 2 := by
  have hL := numberQuadraticEnergy_lower b t ht hs c hc htc u
  have hU : numberQuadraticEnergy b t u ≤ ‖numberHalfMap u‖ ^ 2 := by
    unfold numberQuadraticEnergy
    nlinarith [weightedFieldEnergy_nonneg b t ht hs u]
  have h0 := mul_nonneg hc (sq_nonneg ‖numberDomainEmbedding (1/2) (by norm_num) u‖)
  have hT : 0 ≤ ∑' j, t j := tsum_nonneg ht
  have h1 := mul_nonneg hT (sq_nonneg ‖numberHalfMap u‖)
  rw [phononNumberFormGraph_norm_energy]
  constructor <;> nlinarith

/-- Closedness data built entirely from the proved original-domain estimates.
The existing energy-space theorem supplies completeness, without a new completion. -/
def numberQuadraticCoerciveData (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (htc : ∀ j, t j ≤ c) :
    Spatial.Operators.CoerciveFormData PhononNumberFormGraph Spatial.Bosons.BosonicFockSpace where
  embedding := numberDomainEmbedding (1/2) (by norm_num)
  embedding_injective := numberFormEmbedding_injective
  embedding_dense := numberFormEmbedding_dense
  form := numberQuadraticPairing b t
  hermitian := numberQuadraticPairing_hermitian b t ht hs
  continuous_form := numberQuadraticPairing_continuous b t
  shift := (1/2 : ℝ) * (∑' j, t j) + 1
  lower := 1-c
  upper := (1/2 : ℝ) * (∑' j, t j) + 1
  lower_pos := sub_pos.mpr hc1
  lower_le_upper := by
    have hT : 0 ≤ ∑' j, t j := tsum_nonneg ht
    nlinarith
  lower_bound u := by
    rw [numberQuadraticPairing_self b t ht hs u, Complex.ofReal_re]
    exact (numberQuadraticEnergy_shift_bounds b t ht hs c hc htc u).1
  upper_bound u := by
    rw [numberQuadraticPairing_self b t ht hs u, Complex.ofReal_re]
    exact (numberQuadraticEnergy_shift_bounds b t ht hs c hc htc u).2

/-- Completeness of the actual shifted energy space follows from the verified norm equivalence. -/
theorem numberQuadraticEnergySpace_complete (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (htc : ∀ j, t j ≤ c) :
    CompleteSpace (Spatial.Operators.EnergySpace (numberQuadraticCoerciveData b t ht hs c hc hc1 htc)) :=
  inferInstance

/-- The completed energy embedding has exactly the original Nhalf domain as range. -/
theorem numberQuadraticCompletedEnergy_domain (b : HilbertBasis L ℂ Spatial.Bosons.OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (htc : ∀ j, t j ≤ c) :
    Set.range (Spatial.Operators.completedEnergyEmbedding
      (numberQuadraticCoerciveData b t ht hs c hc hc1 htc)) =
      ((Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain : Set Spatial.Bosons.BosonicFockSpace) := by
  rw [Spatial.Operators.completedEnergyEmbedding_range]
  exact numberFormEmbedding_range

end Spatial.Bosons
