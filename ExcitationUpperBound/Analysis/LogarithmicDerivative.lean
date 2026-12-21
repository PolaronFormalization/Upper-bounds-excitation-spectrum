import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordQuotient
import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordAlgebra
noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

def coordinateLogarithmicDerivative (f : Spatial.EuclideanSpace3 → ℝ) (i : Fin 3)
    (x : Spatial.EuclideanSpace3) : ℝ := coordinateWordDerivative [i] f x/f x

theorem coordinateLogarithmicDerivative_contDiff (f : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ x, f x ≠ 0) (i : Fin 3) :
    ContDiff ℝ ∞ (coordinateLogarithmicDerivative f i) :=
  (coordinateWordDerivative_contDiff_infty f hf [i]).div hf hz

theorem coordinateLogarithmicDerivative_first (f : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ x, f x ≠ 0) (i j : Fin 3) (x : Spatial.EuclideanSpace3) :
    coordinateWordDerivative [j] (coordinateLogarithmicDerivative f i) x =
      coordinateWordDerivative [j,i] f x/f x-
        coordinateWordDerivative [i] f x*coordinateWordDerivative [j] f x/(f x)^2 := by
  exact coordinateWordDerivative_single_div (coordinateWordDerivative [i] f) f
    (coordinateWordDerivative_contDiff_infty f hf [i]) hf hz j x

end Spatial.Analysis
