import ExcitationUpperBound.Analysis.NormalizedBoundedLipschitzTest
noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

theorem lipschitzWith_sub_right_shift (g : Spatial.EuclideanSpace3 → ℝ)
    (L : ℝ≥0) (hL : LipschitzWith L g) (q : Spatial.EuclideanSpace3) :
    LipschitzWith L (fun y => g (y-q)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [dist_sub_right] using hL.dist_le_mul (x-q) (y-q)

theorem boundedLipschitzDistance_shifted_test (g : Spatial.EuclideanSpace3 → ℝ)
    (A L : ℝ≥0) (hA : ∀ x, |g x| ≤ A) (hL : LipschitzWith L g)
    (ν σ : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (q : Spatial.EuclideanSpace3) :
    |(∫ x, g (x-q) ∂ν)-(∫ x, g (x-q) ∂σ)| ≤
      ((A:ℝ)+(L:ℝ)+1)*boundedLipschitzDistance ν σ :=
  boundedLipschitzDistance_bounded_lipschitz_test _ A L (fun x => hA (x-q))
    (lipschitzWith_sub_right_shift g L hL q) ν σ

end Spatial.Analysis
