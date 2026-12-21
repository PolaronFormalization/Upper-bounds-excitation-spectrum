import ExcitationUpperBound.Analysis.Sobolev.SobolevCubePoincare
import ExcitationUpperBound.Analysis.Translation.SpatialAffineMeasure

/-! Translated actual cubes and the H¹ Poincaré inequality on them.
Translation acts on the existing weak graph and preserves the existing E3 volume. -/
noncomputable section
open MeasureTheory Set Filter
namespace Spatial.Analysis

/-- Cube with lower corner `x₀` and common side `h`. -/
def translatedCoordinateCube (x₀ : Spatial.EuclideanSpace3) (h : ℝ) :
    Set Spatial.EuclideanSpace3 :=
  (fun z : Spatial.EuclideanSpace3 => z + x₀) '' coordinateCube 0 h

lemma mem_translatedCoordinateCube (x₀ x : Spatial.EuclideanSpace3) (h : ℝ) :
    x ∈ translatedCoordinateCube x₀ h ↔
      ∀ j : Fin 3, x j ∈ Icc (x₀ j) (x₀ j + h) := by
  constructor
  · rintro ⟨z, hz, rfl⟩ j
    have hj := hz j
    change 0 ≤ z j ∧ z j ≤ h at hj
    change x₀ j ≤ z j + x₀ j ∧ z j + x₀ j ≤ x₀ j + h
    constructor <;> linarith
  · intro hx
    refine ⟨x - x₀, ?_, sub_add_cancel _ _⟩
    intro j
    have hj := hx j
    change 0 ≤ x j - x₀ j ∧ x j - x₀ j ≤ h
    constructor <;> linarith [hj.1, hj.2]

lemma measurePreserving_translatedCoordinateCube (x₀ : Spatial.EuclideanSpace3) (h : ℝ) :
    MeasurePreserving (fun z : Spatial.EuclideanSpace3 => z + x₀)
      ((volume : Measure Spatial.EuclideanSpace3).restrict (coordinateCube 0 h))
      ((volume : Measure Spatial.EuclideanSpace3).restrict (translatedCoordinateCube x₀ h)) := by
  have hp : MeasurePreserving (fun z : Spatial.EuclideanSpace3 => z + x₀) volume volume := by
    simpa only [sub_neg_eq_add] using measurePreserving_spatialTranslation (-x₀)
  exact hp.restrict_image_emb (measurableEmbedding_addRight x₀) (coordinateCube 0 h)

lemma volume_translatedCoordinateCube (x₀ : Spatial.EuclideanSpace3) (h : ℝ) (hh : 0 ≤ h) :
    (volume : Measure Spatial.EuclideanSpace3) (translatedCoordinateCube x₀ h) =
      ENNReal.ofReal (h ^ 3) := by
  have hm := (measurePreserving_translatedCoordinateCube x₀ h).measure_preimage
    MeasurableSet.univ.nullMeasurableSet
  simp only [preimage_univ, Measure.restrict_apply_univ] at hm
  rw [← hm, volume_coordinateCube 0 h hh, sub_zero]

lemma real_volume_translatedCoordinateCube (x₀ : Spatial.EuclideanSpace3)
    (h : ℝ) (hh : 0 ≤ h) :
    (volume : Measure Spatial.EuclideanSpace3).real (translatedCoordinateCube x₀ h) = h ^ 3 := by
  change ((volume : Measure Spatial.EuclideanSpace3) (translatedCoordinateCube x₀ h)).toReal = _
  rw [volume_translatedCoordinateCube x₀ h hh, ENNReal.toReal_ofReal (pow_nonneg hh 3)]

lemma integral_translatedCoordinateCube {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (x₀ : Spatial.EuclideanSpace3) (h : ℝ)
    (F : Spatial.EuclideanSpace3 → E) :
    (∫ x in translatedCoordinateCube x₀ h, F x) =
      ∫ z in coordinateCube 0 h, F (z + x₀) := by
  have hp : MeasurePreserving (fun z : Spatial.EuclideanSpace3 => z + x₀) volume volume := by
    simpa only [sub_neg_eq_add] using measurePreserving_spatialTranslation (-x₀)
  exact hp.setIntegral_image_emb (measurableEmbedding_addRight x₀) F (coordinateCube 0 h)

/-- Exact source cube estimate at an arbitrary lower corner, for actual weak coordinates. -/
theorem sobolev_translated_cube_poincare (g : SobolevWeakSpace 1)
    (x₀ : Spatial.EuclideanSpace3) (h : ℝ) (hh : 0 < h) :
    (∫ x in translatedCoordinateCube x₀ h,
      ‖g.val (SobolevMultiIndex.zero 1) x -
        ((volume : Measure Spatial.EuclideanSpace3).real (translatedCoordinateCube x₀ h))⁻¹ •
          (∫ y in translatedCoordinateCube x₀ h, g.val (SobolevMultiIndex.zero 1) y)‖ ^ 2) ≤
      (3 / 2 : ℝ) * h ^ 2 * (∫ x in translatedCoordinateCube x₀ h,
        ∑ j : Fin 3, ‖g.val (sobolevFirstIndex j) x‖ ^ 2) := by
  classical
  let v := sobolevTranslation 1 (-x₀) g
  have he (β : SobolevMultiIndex 1) :
      v.val β =ᵐ[(volume : Measure Spatial.EuclideanSpace3).restrict (coordinateCube 0 h)]
        fun z => g.val β (z + x₀) := by
    apply ae_restrict_of_ae
    filter_upwards [lpTranslation_ae 2 (-x₀) (g.val β)] with z hz
    change lpTranslation 2 (-x₀) (g.val β) z = g.val β (z + x₀)
    change lpTranslation 2 (-x₀) (g.val β) z = g.val β (z - (-x₀)) at hz
    simpa only [sub_neg_eq_add] using hz
  have hmean : (∫ z in coordinateCube 0 h, v.val (SobolevMultiIndex.zero 1) z) =
      ∫ x in translatedCoordinateCube x₀ h, g.val (SobolevMultiIndex.zero 1) x := by
    rw [integral_translatedCoordinateCube]
    exact integral_congr_ae (he _)
  have hmass : (volume : Measure Spatial.EuclideanSpace3).real (coordinateCube 0 h) =
      (volume : Measure Spatial.EuclideanSpace3).real (translatedCoordinateCube x₀ h) := by
    rw [real_volume_coordinateCube 0 h hh.le,
      real_volume_translatedCoordinateCube x₀ h hh.le, sub_zero]
  have hleft : (∫ z in coordinateCube 0 h,
      ‖v.val (SobolevMultiIndex.zero 1) z -
        ((volume : Measure Spatial.EuclideanSpace3).real (coordinateCube 0 h))⁻¹ •
          (∫ y in coordinateCube 0 h, v.val (SobolevMultiIndex.zero 1) y)‖ ^ 2) =
      ∫ x in translatedCoordinateCube x₀ h,
        ‖g.val (SobolevMultiIndex.zero 1) x -
          ((volume : Measure Spatial.EuclideanSpace3).real (translatedCoordinateCube x₀ h))⁻¹ •
            (∫ y in translatedCoordinateCube x₀ h, g.val (SobolevMultiIndex.zero 1) y)‖ ^ 2 := by
    rw [integral_translatedCoordinateCube, hmean, hmass]
    apply integral_congr_ae
    filter_upwards [he (SobolevMultiIndex.zero 1)] with z hz
    rw [hz]
  have hright : (∫ z in coordinateCube 0 h, ∑ j : Fin 3, ‖v.val (sobolevFirstIndex j) z‖ ^ 2) =
      ∫ x in translatedCoordinateCube x₀ h, ∑ j : Fin 3, ‖g.val (sobolevFirstIndex j) x‖ ^ 2 := by
    rw [integral_translatedCoordinateCube]
    have hj : ∀ᵐ z ∂(volume : Measure Spatial.EuclideanSpace3).restrict (coordinateCube 0 h),
        ∀ j : Fin 3, v.val (sobolevFirstIndex j) z = g.val (sobolevFirstIndex j) (z + x₀) := by
      rw [ae_all_iff]
      exact fun j => he (sobolevFirstIndex j)
    apply integral_congr_ae
    filter_upwards [hj] with z hz
    simp_rw [hz]
  have hb := sobolev_cube_poincare v 0 h hh
  rw [sub_zero, hleft, hright] at hb
  exact hb

end Spatial.Analysis
