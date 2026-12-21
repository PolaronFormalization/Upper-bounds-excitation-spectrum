import ExcitationUpperBound.Analysis.Localization.CubeEnergyDoubleIntegrals
import ExcitationUpperBound.Analysis.Localization.CubeVarianceIdentity

/-! The compact-test cube Poincaré inequality `eq:v4-cube-poincare`.
The average is the literal normalized ordinary set integral on the actual
E3 cube. Division of the proved `3h^5` pairwise bound by `2h^3` yields
exactly `(3/2)h^2`. Passage to the weak Sobolev graph is separate. -/
noncomputable section
open MeasureTheory Set

namespace Spatial.Analysis

/-- The exact source cube Poincaré estimate for actual compact smooth representatives. -/
theorem cube_poincare_compactTest (φ : CompactSchwartzTest)
    (a b : ℝ) (hab : a < b) :
    (∫ x in coordinateCube a b,
      ‖φ.val x - ((volume : Measure Spatial.EuclideanSpace3).real (coordinateCube a b))⁻¹ •
        (∫ y in coordinateCube a b, φ.val y)‖ ^ 2) ≤
      (3 / 2 : ℝ) * (b - a) ^ 2 * (∫ x in coordinateCube a b,
        ∑ j : Fin 3, ‖fderiv ℝ φ.val x (momentumAxis j)‖ ^ 2) := by
  letI : IsFiniteMeasure ((volume : Measure Spatial.EuclideanSpace3).restrict (coordinateCube a b)) :=
    isFiniteMeasure_coordinateCube a b hab.le
  have hφ : MemLp (φ.val : Spatial.EuclideanSpace3 → ℂ) 2
      ((volume : Measure Spatial.EuclideanSpace3).restrict (coordinateCube a b)) :=
    (φ.val.memLp 2 volume).mono_measure Measure.restrict_le_self
  have hmass : 0 < (volume : Measure Spatial.EuclideanSpace3).real (coordinateCube a b) := by
    rw [real_volume_coordinateCube a b hab.le]
    exact pow_pos (sub_pos.mpr hab) 3
  rw [setIntegral_norm_sub_average_sq_eq_half_double_integral
    (volume : Measure Spatial.EuclideanSpace3) (coordinateCube a b) hmass hφ]
  calc
    _ ≤ (2 * (volume : Measure Spatial.EuclideanSpace3).real (coordinateCube a b))⁻¹ *
        (3 * (b - a) ^ 5 * (∫ x in coordinateCube a b,
          ∑ j : Fin 3, ‖fderiv ℝ φ.val x (momentumAxis j)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (cube_double_difference_sq_le φ a b hab.le)
        (inv_nonneg.mpr (mul_nonneg (by norm_num) hmass.le))
    _ = _ := by
      rw [real_volume_coordinateCube a b hab.le]
      field_simp [(sub_pos.mpr hab).ne']
      <;> ring

end Spatial.Analysis
