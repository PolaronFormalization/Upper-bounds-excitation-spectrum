import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeKernelSymmetry

/-! The pointwise algebra used after testing the positive mode with f²/p.
Integrability and the actual test identity belong to subsequent units. -/
noncomputable section
namespace Spatial.Analysis

lemma positiveHalfSpaceMode_ground_pair_algebra
    (n : Spatial.EuclideanSpace3) (x y : Spatial.EuclideanSpace3)
    (p z : Spatial.EuclideanSpace3 → ℝ) :
    (1 / 2 : ℝ) * positiveHalfSpaceModeKernel n x y * p x * p y *
        (z x - z y) ^ 2 =
      (1 / 2 : ℝ) * positiveHalfSpaceModeKernel n x y * p x * p y *
        ((z x) ^ 2 + (z y) ^ 2) -
        positiveHalfSpaceModeKernel n x y * (p x * z x) * (p y * z y) := by
  ring

end Spatial.Analysis
