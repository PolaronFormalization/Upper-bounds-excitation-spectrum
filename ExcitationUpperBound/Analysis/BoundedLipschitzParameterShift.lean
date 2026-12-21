import ExcitationUpperBound.Fiber.ShiftedBoundedLipschitzTest
noncomputable section
open MeasureTheory Filter
open scoped NNReal
namespace Spatial.Analysis

theorem integrable_bounded_lipschitz_shift (g : Spatial.EuclideanSpace3 → ℝ)
    (A L : ℝ≥0) (hA : ∀ x, |g x| ≤ A) (hL : LipschitzWith L g)
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] (q : Spatial.EuclideanSpace3) :
    Integrable (fun y => g (y-q)) ν := by
  apply (integrable_const (A:ℝ)).mono'
    (hL.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  filter_upwards [] with y
  rw [Real.norm_eq_abs]
  exact hA (y-q)

theorem integral_bounded_lipschitz_parameter_shift (g : Spatial.EuclideanSpace3 → ℝ)
    (A L : ℝ≥0) (hA : ∀ x, |g x| ≤ A) (hL : LipschitzWith L g)
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] (q r : Spatial.EuclideanSpace3) :
    |(∫ y, g (y-q) ∂ν)-(∫ y, g (y-r) ∂ν)| ≤ (L:ℝ)*ν.real Set.univ*dist q r := by
  rw [←integral_sub (integrable_bounded_lipschitz_shift g A L hA hL ν q)
    (integrable_bounded_lipschitz_shift g A L hA hL ν r)]
  have hp (y : Spatial.EuclideanSpace3) : ‖g (y-q)-g (y-r)‖ ≤ (L:ℝ)*dist q r := by
    rw [Real.norm_eq_abs]
    simpa only [Real.dist_eq,dist_sub_left] using hL.dist_le_mul (y-q) (y-r)
  have h := norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall hp)
  rw [Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

end Spatial.Analysis
