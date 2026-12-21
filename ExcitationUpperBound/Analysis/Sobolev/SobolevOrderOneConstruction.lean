import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneIndices

/-! Assemble an actual order-one Sobolev graph element from its L² value and
three verified weak derivatives, retaining the original graph carrier. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

def sobolevOrderOneCoordinates (u : Spatial.OnePhonon) (d : Fin 3 → Spatial.OnePhonon) :
    SobolevAmbient 1 :=
  WithLp.toLp 2 (fun β => match sobolevOrderOneIndexEquiv.symm β with
    | none => u
    | some j => d j)

@[simp] lemma sobolevOrderOneCoordinates_zero (u : Spatial.OnePhonon)
    (d : Fin 3 → Spatial.OnePhonon) :
    sobolevOrderOneCoordinates u d (SobolevMultiIndex.zero 1) = u := by
  change (match sobolevOrderOneIndexEquiv.symm (sobolevOrderOneIndexEquiv none) with
    | none => u | some j => d j) = u
  simp only [Equiv.symm_apply_apply]

@[simp] lemma sobolevOrderOneCoordinates_first (u : Spatial.OnePhonon)
    (d : Fin 3 → Spatial.OnePhonon) (j : Fin 3) :
    sobolevOrderOneCoordinates u d (sobolevFirstIndex j) = d j := by
  change (match sobolevOrderOneIndexEquiv.symm (sobolevOrderOneIndexEquiv (some j)) with
    | none => u | some i => d i) = d j
  simp only [Equiv.symm_apply_apply]

theorem sobolevOrderOneCoordinates_mem (u : Spatial.OnePhonon)
    (d : Fin 3 → Spatial.OnePhonon)
    (h : ∀ j : Fin 3, ∀ φ : CompactSchwartzTest,
      ⟪CompactSchwartzTest.toLp 2 φ, d j⟫_ℂ =
        -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ), u⟫_ℂ) :
    sobolevOrderOneCoordinates u d ∈ sobolevWeakGraph 1 := by
  apply (mem_sobolevWeakGraph_iff _).mpr
  intro β φ
  obtain ⟨o, rfl⟩ := sobolevOrderOneIndexEquiv.surjective β
  cases o with
  | none =>
    change ⟪CompactSchwartzTest.toLp 2 φ,
      sobolevOrderOneCoordinates u d (SobolevMultiIndex.zero 1)⟫_ℂ =
      (-1 : ℂ) ^ (SobolevMultiIndex.zero 1).degree *
        ⟪CompactSchwartzTest.toLp 2 (sobolevTestDerivative (SobolevMultiIndex.zero 1) φ),
          sobolevOrderOneCoordinates u d (SobolevMultiIndex.zero 1)⟫_ℂ
    rw [sobolevOrderOneCoordinates_zero, sobolevTestDerivative_zero]
    simp [SobolevMultiIndex.degree, SobolevMultiIndex.zero]
  | some j =>
    change ⟪CompactSchwartzTest.toLp 2 φ,
      sobolevOrderOneCoordinates u d (sobolevFirstIndex j)⟫_ℂ =
      (-1 : ℂ) ^ (sobolevFirstIndex j).degree *
        ⟪CompactSchwartzTest.toLp 2 (sobolevTestDerivative (sobolevFirstIndex j) φ),
          sobolevOrderOneCoordinates u d (SobolevMultiIndex.zero 1)⟫_ℂ
    rw [sobolevOrderOneCoordinates_first, sobolevOrderOneCoordinates_zero,
      sobolevTestDerivative_firstIndex]
    have hd : (sobolevFirstIndex j).degree = 1 := by
      unfold sobolevFirstIndex
      rw [SobolevMultiIndex.degree_increment]
      simp [SobolevMultiIndex.degree, SobolevMultiIndex.zero]
    simpa only [hd, pow_one, neg_one_mul] using h j φ

def sobolevOrderOneOfWeakDerivatives (u : Spatial.OnePhonon)
    (d : Fin 3 → Spatial.OnePhonon)
    (h : ∀ j : Fin 3, ∀ φ : CompactSchwartzTest,
      ⟪CompactSchwartzTest.toLp 2 φ, d j⟫_ℂ =
        -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ), u⟫_ℂ) :
    SobolevWeakSpace 1 :=
  ⟨sobolevOrderOneCoordinates u d, sobolevOrderOneCoordinates_mem u d h⟩

end Spatial.Analysis
