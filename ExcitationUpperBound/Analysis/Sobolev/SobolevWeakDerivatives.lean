import ExcitationUpperBound.Analysis.Sobolev.SobolevWeakGraph
import ExcitationUpperBound.Analysis.CoordinateDerivativeWords
import Mathlib.Data.List.Count

/-! Adjacent weak derivative equations on the existing Sobolev graph, for
`SobolevGraphCore` (`lem:v4-sobolev-core`). The index, Hilbert carrier, tests,
and derivative operators are those already used in `SobolevWeakGraph`.
No multiplication or core approximation theorem is asserted here. -/
noncomputable section
open MeasureTheory Finset
open scoped Topology InnerProductSpace

namespace Spatial.Analysis
namespace SobolevMultiIndex

/-- Add one derivative in coordinate `j` within the same bounded-order index set. -/
def increment {m : ℕ} (β : SobolevMultiIndex m) (j : Fin 3)
    (horder : β.degree + 1 ≤ m) : SobolevMultiIndex m :=
  ⟨fun i => β.val i + if i = j then 1 else 0, by
    simpa [degree, Finset.sum_add_distrib] using horder⟩

@[simp] lemma increment_apply {m : ℕ} (β : SobolevMultiIndex m) (j i : Fin 3)
    (horder : β.degree + 1 ≤ m) :
    (β.increment j horder).val i = β.val i + if i = j then 1 else 0 := rfl

@[simp] lemma degree_increment {m : ℕ} (β : SobolevMultiIndex m) (j : Fin 3)
    (horder : β.degree + 1 ≤ m) : (β.increment j horder).degree = β.degree + 1 := by
  simp [degree, increment, Finset.sum_add_distrib]

/-- The canonical replicated word contains each coordinate with its exact multiplicity. -/
lemma word_count {m : ℕ} (β : SobolevMultiIndex m) (i : Fin 3) :
    β.word.count i = β.val i := by
  fin_cases i <;> simp [word, List.count_replicate]

/-- Appending one coordinate produces precisely the incremented multiindex word,
up to a permutation justified by its exact coordinate counts. -/
lemma word_increment_perm {m : ℕ} (β : SobolevMultiIndex m) (j : Fin 3)
    (horder : β.degree + 1 ≤ m) :
    (β.increment j horder).word.Perm (β.word ++ [j]) := by
  apply List.perm_iff_count.mpr
  intro i
  rw [word_count, List.count_append, word_count, increment_apply]
  by_cases h : i = j
  · subst i
    simp
  · simp [h, Ne.symm h]

end SobolevMultiIndex

namespace CompactSchwartzTest

/-- Concatenating words means applying the right-hand word first. -/
lemma coordinateWordDerivative_append (w z : List (Fin 3)) (φ : CompactSchwartzTest) :
    coordinateWordDerivative (w ++ z) φ =
      coordinateWordDerivative w (coordinateWordDerivative z φ) := by
  simp only [coordinateWordDerivative, List.foldr_append]

end CompactSchwartzTest

/-- The zeroth canonical test derivative is exactly the original test. -/
lemma sobolevTestDerivative_zero (m : ℕ) (φ : CompactSchwartzTest) :
    sobolevTestDerivative (SobolevMultiIndex.zero m) φ = φ := by
  rw [sobolevTestDerivative, ← CompactSchwartzTest.coordinateWordDerivative_eq_iterated]
  simp [SobolevMultiIndex.zero, SobolevMultiIndex.word,
    CompactSchwartzTest.coordinateWordDerivative]

/-- Smooth coordinate commutation allows the new derivative to act first on the test. -/
lemma sobolevTestDerivative_increment {m : ℕ} (β : SobolevMultiIndex m) (j : Fin 3)
    (horder : β.degree + 1 ≤ m) (φ : CompactSchwartzTest) :
    sobolevTestDerivative (β.increment j horder) φ =
      sobolevTestDerivative β (CompactSchwartzTest.coordinateDerivative j φ) := by
  unfold sobolevTestDerivative
  rw [← CompactSchwartzTest.coordinateWordDerivative_eq_iterated,
    ← CompactSchwartzTest.coordinateWordDerivative_eq_iterated]
  rw [CompactSchwartzTest.coordinateWordDerivative_perm (β.word_increment_perm j horder),
    CompactSchwartzTest.coordinateWordDerivative_append]
  rfl

/-- Every adjacent pair in the actual graph satisfies the first-order weak equation.
The sign uses the established convention that the inner product is linear in its
second argument. -/
lemma sobolevWeakGraph_adjacent_identity {m : ℕ} {g : SobolevAmbient m}
    (hg : g ∈ sobolevWeakGraph m) (β : SobolevMultiIndex m) (j : Fin 3)
    (horder : β.degree + 1 ≤ m) (φ : CompactSchwartzTest) :
    ⟪CompactSchwartzTest.toLp 2 φ, g (β.increment j horder)⟫_ℂ =
      -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ), g β⟫_ℂ := by
  have hnext := (mem_sobolevWeakGraph_iff g).mp hg (β.increment j horder) φ
  have hbase := (mem_sobolevWeakGraph_iff g).mp hg β
    (CompactSchwartzTest.coordinateDerivative j φ)
  rw [sobolevTestDerivative_increment, SobolevMultiIndex.degree_increment] at hnext
  rw [hnext, hbase, pow_succ]
  ring

lemma sobolevWeakSpace_adjacent_identity {m : ℕ} (g : SobolevWeakSpace m)
    (β : SobolevMultiIndex m) (j : Fin 3) (horder : β.degree + 1 ≤ m)
    (φ : CompactSchwartzTest) :
    ⟪CompactSchwartzTest.toLp 2 φ, g.val (β.increment j horder)⟫_ℂ =
      -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ), g.val β⟫_ℂ :=
  sobolevWeakGraph_adjacent_identity g.property β j horder φ

end Spatial.Analysis
