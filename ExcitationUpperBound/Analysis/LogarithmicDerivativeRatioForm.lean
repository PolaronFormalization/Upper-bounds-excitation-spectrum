import ExcitationUpperBound.Analysis.LogarithmicDerivativeSecond
noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

theorem coordinateLogarithmicDerivative_first_ratio (f : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ x, f x ≠ 0) (i j : Fin 3) (x : Spatial.EuclideanSpace3) :
    coordinateWordDerivative [j] (coordinateLogarithmicDerivative f i) x =
      coordinateWordDerivative [j,i] f x/f x-
        (coordinateWordDerivative [i] f x/f x)*(coordinateWordDerivative [j] f x/f x) := by
  rw [coordinateLogarithmicDerivative_first f hf hz i j x]
  field_simp [hz x]
  <;> ring

theorem coordinateLogarithmicDerivative_second_ratio (f : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ x, f x ≠ 0) (i j k : Fin 3) (x : Spatial.EuclideanSpace3) :
    coordinateWordDerivative [k,j] (coordinateLogarithmicDerivative f i) x =
      coordinateWordDerivative [k,j,i] f x/f x-
        (coordinateWordDerivative [j,i] f x/f x)*(coordinateWordDerivative [k] f x/f x)-
        (coordinateWordDerivative [k,i] f x/f x)*(coordinateWordDerivative [j] f x/f x)-
        (coordinateWordDerivative [i] f x/f x)*(coordinateWordDerivative [k,j] f x/f x)+
        2*(coordinateWordDerivative [i] f x/f x)*(coordinateWordDerivative [j] f x/f x)*
          (coordinateWordDerivative [k] f x/f x) := by
  rw [coordinateLogarithmicDerivative_second f hf hz i j k x]
  field_simp [hz x]
  <;> ring

end Spatial.Analysis
