import ExcitationUpperBound.Analysis.LogarithmicDerivative
import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordSquareDerivative
noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

theorem coordinateLogarithmicDerivative_second (f : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ x, f x ≠ 0) (i j k : Fin 3) (x : Spatial.EuclideanSpace3) :
    coordinateWordDerivative [k,j] (coordinateLogarithmicDerivative f i) x =
      coordinateWordDerivative [k,j,i] f x/f x-
        (coordinateWordDerivative [j,i] f x*coordinateWordDerivative [k] f x+
          coordinateWordDerivative [k,i] f x*coordinateWordDerivative [j] f x+
          coordinateWordDerivative [i] f x*coordinateWordDerivative [k,j] f x)/(f x)^2+
        2*coordinateWordDerivative [i] f x*coordinateWordDerivative [j] f x*
          coordinateWordDerivative [k] f x/(f x)^3 := by
  let A := fun y => coordinateWordDerivative [j,i] f y/f y
  let B := fun y => (coordinateWordDerivative [i] f y*coordinateWordDerivative [j] f y)/(f y)^2
  have hA : ContDiff ℝ ∞ A := (coordinateWordDerivative_contDiff_infty f hf [j,i]).div hf hz
  have hB : ContDiff ℝ ∞ B :=
    ((coordinateWordDerivative_contDiff_infty f hf [i]).mul
      (coordinateWordDerivative_contDiff_infty f hf [j])).div (hf.pow 2) (fun y => pow_ne_zero 2 (hz y))
  have he : coordinateWordDerivative [j] (coordinateLogarithmicDerivative f i) = fun y => A y-B y :=
    funext (coordinateLogarithmicDerivative_first f hf hz i j)
  change coordinateWordDerivative [k] (coordinateWordDerivative [j] (coordinateLogarithmicDerivative f i)) x = _
  rw [he,coordinateWordDerivative_sub A B hA hB [k]]
  dsimp only [A,B]
  rw [coordinateWordDerivative_single_div _ f (coordinateWordDerivative_contDiff_infty f hf [j,i]) hf hz k x,
    coordinateWordDerivative_single_div _ (fun y => (f y)^2)
      ((coordinateWordDerivative_contDiff_infty f hf [i]).mul (coordinateWordDerivative_contDiff_infty f hf [j]))
      (hf.pow 2) (fun y => pow_ne_zero 2 (hz y)) k x,
    coordinateWordDerivative_single_mul _ _ (coordinateWordDerivative_contDiff_infty f hf [i])
      (coordinateWordDerivative_contDiff_infty f hf [j]) k x,
    coordinateWordDerivative_single_square f hf k x]
  have hd1 : coordinateWordDerivative [k] (coordinateWordDerivative [j,i] f) = coordinateWordDerivative [k,j,i] f := rfl
  have hd2 : coordinateWordDerivative [k] (coordinateWordDerivative [i] f) = coordinateWordDerivative [k,i] f := rfl
  have hd3 : coordinateWordDerivative [k] (coordinateWordDerivative [j] f) = coordinateWordDerivative [k,j] f := rfl
  rw [hd1,hd2,hd3]
  field_simp [hz x]
  <;> ring

end Spatial.Analysis
