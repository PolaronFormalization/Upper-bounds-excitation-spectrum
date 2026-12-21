import ExcitationUpperBound.Analysis.Sobolev.SobolevSixEmbedding

/-! Exact enumeration of the existing order-one Sobolev index set. -/
noncomputable section
open Finset
namespace Spatial.Analysis

@[simp] lemma sobolevFirstIndex_apply (i j : Fin 3) :
    (sobolevFirstIndex i).val j = if j = i then 1 else 0 := by
  change 0 + (if j = i then 1 else 0) = _
  simp only [zero_add]

/-- Order one consists exactly of the zeroth and three first-derivative coordinates. -/
def sobolevOrderOneIndexMap : Option (Fin 3) → SobolevMultiIndex 1
  | none => SobolevMultiIndex.zero 1
  | some j => sobolevFirstIndex j

lemma sobolevOrderOneIndexMap_injective : Function.Injective sobolevOrderOneIndexMap := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      have he := congrArg (fun β : SobolevMultiIndex 1 => β.val j) h
      simp [sobolevOrderOneIndexMap, SobolevMultiIndex.zero] at he
  | some i =>
    cases b with
    | none =>
      have he := congrArg (fun β : SobolevMultiIndex 1 => β.val i) h
      simp [sobolevOrderOneIndexMap, SobolevMultiIndex.zero] at he
    | some j =>
      have he := congrArg (fun β : SobolevMultiIndex 1 => β.val i) h
      simp only [sobolevOrderOneIndexMap, sobolevFirstIndex_apply, ite_true] at he
      by_cases hij : i = j
      · exact congrArg some hij
      · simp [hij] at he

lemma sobolevOrderOneIndexMap_surjective : Function.Surjective sobolevOrderOneIndexMap := by
  intro β
  have hb := β.property
  rw [Fin.sum_univ_three] at hb
  have hc : (β.val 0 = 0 ∧ β.val 1 = 0 ∧ β.val 2 = 0) ∨
      (β.val 0 = 1 ∧ β.val 1 = 0 ∧ β.val 2 = 0) ∨
      (β.val 0 = 0 ∧ β.val 1 = 1 ∧ β.val 2 = 0) ∨
      (β.val 0 = 0 ∧ β.val 1 = 0 ∧ β.val 2 = 1) := by omega
  rcases hc with h | h | h | h
  · refine ⟨none, Subtype.ext (funext fun j => ?_)⟩
    fin_cases j <;> simp [sobolevOrderOneIndexMap, SobolevMultiIndex.zero, h.1, h.2.1, h.2.2]
  · refine ⟨some 0, Subtype.ext (funext fun j => ?_)⟩
    fin_cases j <;> simp [sobolevOrderOneIndexMap, h.1, h.2.1, h.2.2]
  · refine ⟨some 1, Subtype.ext (funext fun j => ?_)⟩
    fin_cases j <;> simp [sobolevOrderOneIndexMap, h.1, h.2.1, h.2.2]
  · refine ⟨some 2, Subtype.ext (funext fun j => ?_)⟩
    fin_cases j <;> simp [sobolevOrderOneIndexMap, h.1, h.2.1, h.2.2]

/-- An enumeration, preserving the canonical previously constructed indices. -/
def sobolevOrderOneIndexEquiv : Option (Fin 3) ≃ SobolevMultiIndex 1 :=
  Equiv.ofBijective sobolevOrderOneIndexMap
    ⟨sobolevOrderOneIndexMap_injective, sobolevOrderOneIndexMap_surjective⟩

lemma sum_sobolevOrderOneIndex {A : Type*} [AddCommMonoid A]
    (f : SobolevMultiIndex 1 → A) :
    (∑ β, f β) = f (SobolevMultiIndex.zero 1) + ∑ j : Fin 3, f (sobolevFirstIndex j) := by
  rw [← sobolevOrderOneIndexEquiv.sum_comp]
  change (∑ o : Option (Fin 3), f (sobolevOrderOneIndexMap o)) = _
  simp [sobolevOrderOneIndexMap]

lemma sobolevOrderOne_norm_sq (g : SobolevWeakSpace 1) :
    ‖g‖ ^ 2 = ‖g.val (SobolevMultiIndex.zero 1)‖ ^ 2 + sobolevGradientNorm g ^ 2 := by
  rw [sobolevWeakSpace_norm_sq, sum_sobolevOrderOneIndex]
  unfold sobolevGradientNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]

end Spatial.Analysis
