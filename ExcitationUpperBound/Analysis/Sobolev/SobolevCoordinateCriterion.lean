import ExcitationUpperBound.Analysis.Sobolev.SobolevWeakDerivatives

/-! First-order coordinate identities characterize the existing weak Sobolev
graph. This is a criterion on `SobolevAmbient`, not a new Sobolev carrier. -/
noncomputable section
open MeasureTheory Finset
open scoped Topology InnerProductSpace

namespace Spatial.Analysis
namespace SobolevMultiIndex

lemma eq_zero_of_degree_eq_zero {m : ℕ} (β : SobolevMultiIndex m)
    (hβ : β.degree = 0) : β = zero m := by
  apply Subtype.ext
  funext j
  have hj : β.val j ≤ β.degree :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (β.val i)) (Finset.mem_univ j)
  change β.val j = 0
  exact Nat.eq_zero_of_le_zero (hj.trans_eq hβ)

lemma exists_positive_coordinate {m : ℕ} (β : SobolevMultiIndex m)
    (hβ : 0 < β.degree) : ∃ j : Fin 3, 0 < β.val j := by
  by_contra hn
  have hz : ∀ j, β.val j = 0 := fun j => Nat.eq_zero_of_not_pos (not_exists.mp hn j)
  simp [degree, hz] at hβ

/-- Remove one occurrence of coordinate `j`, retaining the same bounded-order index set. -/
def decrement {m : ℕ} (β : SobolevMultiIndex m) (j : Fin 3) : SobolevMultiIndex m :=
  ⟨fun i => β.val i - if i = j then 1 else 0,
    (Finset.sum_le_sum (fun i _ => Nat.sub_le (β.val i) _)).trans β.property⟩

@[simp] lemma decrement_apply {m : ℕ} (β : SobolevMultiIndex m) (j i : Fin 3) :
    (β.decrement j).val i = β.val i - if i = j then 1 else 0 := rfl

lemma degree_decrement_add_one {m : ℕ} (β : SobolevMultiIndex m) (j : Fin 3)
    (hj : 0 < β.val j) : (β.decrement j).degree + 1 = β.degree := by
  have hval : ∀ i, β.val i = (β.decrement j).val i + if i = j then 1 else 0 := by
    intro i
    by_cases hi : i = j
    · subst i
      simp only [decrement_apply]
      split_ifs <;> omega
    · simp [decrement_apply, hi]
  calc
    (β.decrement j).degree + 1 =
        ∑ i : Fin 3, ((β.decrement j).val i + if i = j then 1 else 0) := by
      simp [degree, Finset.sum_add_distrib]
    _ = β.degree := by
      unfold degree
      apply Finset.sum_congr rfl
      intro i _
      exact (hval i).symm

lemma increment_decrement {m : ℕ} (β : SobolevMultiIndex m) (j : Fin 3)
    (hj : 0 < β.val j) (horder : (β.decrement j).degree + 1 ≤ m) :
    (β.decrement j).increment j horder = β := by
  apply Subtype.ext
  funext i
  simp only [increment_apply, decrement_apply]
  by_cases hi : i = j
  · subst i
    split_ifs <;> omega
  · simp [hi]

end SobolevMultiIndex

/-- The adjacent first-order equations imply every canonical higher-order
weak equation in the existing graph definition. -/
theorem mem_sobolevWeakGraph_of_adjacent_identities {m : ℕ} (g : SobolevAmbient m)
    (h : ∀ β : SobolevMultiIndex m, ∀ j : Fin 3, ∀ horder : β.degree + 1 ≤ m,
      ∀ φ : CompactSchwartzTest,
      ⟪CompactSchwartzTest.toLp 2 φ, g (β.increment j horder)⟫_ℂ =
        -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ), g β⟫_ℂ) :
    g ∈ sobolevWeakGraph m := by
  apply (mem_sobolevWeakGraph_iff g).mpr
  suffices hall : ∀ d : ℕ, ∀ β : SobolevMultiIndex m, β.degree = d →
      ∀ φ : CompactSchwartzTest,
      ⟪CompactSchwartzTest.toLp 2 φ, g β⟫_ℂ = (-1 : ℂ) ^ β.degree *
        ⟪CompactSchwartzTest.toLp 2 (sobolevTestDerivative β φ),
          g (SobolevMultiIndex.zero m)⟫_ℂ by
    intro β φ
    exact hall β.degree β rfl φ
  intro d
  induction d with
  | zero =>
    intro β hdegree φ
    have hzero := β.eq_zero_of_degree_eq_zero hdegree
    subst β
    rw [sobolevTestDerivative_zero, hdegree]
    simp
  | succ d ih =>
    intro β hdegree φ
    obtain ⟨j, hj⟩ := β.exists_positive_coordinate (by omega)
    let γ := β.decrement j
    have hdeg : γ.degree + 1 = β.degree := β.degree_decrement_add_one j hj
    have hγdegree : γ.degree = d := by omega
    have horder : γ.degree + 1 ≤ m := hdeg.trans_le β.property
    have hrec : γ.increment j horder = β := β.increment_decrement j hj horder
    have hadj := h γ j horder φ
    rw [hrec] at hadj
    have hprev := ih γ hγdegree (CompactSchwartzTest.coordinateDerivative j φ)
    have htest : sobolevTestDerivative β φ =
        sobolevTestDerivative γ (CompactSchwartzTest.coordinateDerivative j φ) := by
      rw [← hrec, sobolevTestDerivative_increment]
    rw [hadj, hprev, htest, hdegree, hγdegree, pow_succ]
    ring

/-- The coordinate criterion in both directions, with the first-order sign
coming from the fixed inner-product convention. -/
theorem mem_sobolevWeakGraph_iff_adjacent_identities {m : ℕ} (g : SobolevAmbient m) :
    g ∈ sobolevWeakGraph m ↔
      ∀ β : SobolevMultiIndex m, ∀ j : Fin 3, ∀ horder : β.degree + 1 ≤ m,
      ∀ φ : CompactSchwartzTest,
      ⟪CompactSchwartzTest.toLp 2 φ, g (β.increment j horder)⟫_ℂ =
        -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ), g β⟫_ℂ := by
  constructor
  · intro hg β j horder φ
    exact sobolevWeakGraph_adjacent_identity hg β j horder φ
  · exact mem_sobolevWeakGraph_of_adjacent_identities g

end Spatial.Analysis
