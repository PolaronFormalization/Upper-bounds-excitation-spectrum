import ExcitationUpperBound.Pekar.Translations.Translation
import ExcitationUpperBound.Pekar.VanishingCubes

/-! Centering the actual lattice cubes with the existing H¹ translations. -/
noncomputable section
open MeasureTheory Filter Set
namespace Spatial.Analysis

lemma mem_pekarLatticeCube_add_corner (a : Fin 3 → ℤ) (x : Spatial.EuclideanSpace3) :
    x ∈ pekarLatticeCube 0 ↔ x + pekarLatticeCorner a ∈ pekarLatticeCube a := by
  change (∀ j : Fin 3, ((0 : ℤ) : ℝ) ≤ x j ∧ x j < ((0 : ℤ) : ℝ) + 1) ↔ _
  simp only [Int.cast_zero, zero_add, pekarLatticeCube, mem_setOf_eq,
    PiLp.add_apply, pekarLatticeCorner_apply]
  constructor
  · intro hx j
    constructor <;> linarith [(hx j).1, (hx j).2]
  · intro hx j
    constructor <;> linarith [(hx j).1, (hx j).2]

/-- Translation by the negative corner moves the concentrated cube to the
fixed unit cube, with exactly the same actual local L² mass. -/
theorem pekar_cube_mass_center (a : Fin 3 → ℤ) (u : SobolevWeakSpace 1) :
    (∫ x in pekarLatticeCube 0,
      ‖(sobolevTranslation 1 (-pekarLatticeCorner a) u).val (SobolevMultiIndex.zero 1) x‖ ^ 2) =
    ∫ x in pekarLatticeCube a, ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ 2 := by
  let c := pekarLatticeCorner a
  have hae := lpTranslation_ae 2 (-c) (u.val (SobolevMultiIndex.zero 1))
  have he : (∫ x in pekarLatticeCube 0,
      ‖(sobolevTranslation 1 (-c) u).val (SobolevMultiIndex.zero 1) x‖ ^ 2) =
      ∫ x in pekarLatticeCube 0, ‖u.val (SobolevMultiIndex.zero 1) (x + c)‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hae] with x hx
    change ‖lpTranslation 2 (-c) (u.val (SobolevMultiIndex.zero 1)) x‖ ^ 2 = _
    rw [hx, sub_neg_eq_add]
  rw [he, ← integral_indicator (measurableSet_pekarLatticeCube 0),
    ← integral_indicator (measurableSet_pekarLatticeCube a)]
  have hid (x : Spatial.EuclideanSpace3) :
      (pekarLatticeCube 0).indicator (fun y => ‖u.val (SobolevMultiIndex.zero 1) (y + c)‖ ^ 2) x =
      (pekarLatticeCube a).indicator (fun y => ‖u.val (SobolevMultiIndex.zero 1) y‖ ^ 2) (x + c) := by
    by_cases hx : x ∈ pekarLatticeCube 0
    · rw [indicator_of_mem hx, indicator_of_mem ((mem_pekarLatticeCube_add_corner a x).mp hx)]
    · rw [indicator_of_notMem hx,
        indicator_of_notMem (fun h => hx ((mem_pekarLatticeCube_add_corner a x).mpr h))]
  simp_rw [hid]
  apply (measurePreserving_add_right (volume : Measure Spatial.EuclideanSpace3) c).integral_comp
  exact (Homeomorph.addRight c).measurableEmbedding

end Spatial.Analysis
