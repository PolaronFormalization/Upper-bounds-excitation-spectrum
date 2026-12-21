import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordQuotient
noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

theorem coordinateWordDerivative_single_square (f : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    coordinateWordDerivative [j] (fun y => (f y)^2) x =
      2*f x*coordinateWordDerivative [j] f x := by
  simp only [pow_two]
  rw [coordinateWordDerivative_single_mul f f hf hf j x]
  ring

end Spatial.Analysis
