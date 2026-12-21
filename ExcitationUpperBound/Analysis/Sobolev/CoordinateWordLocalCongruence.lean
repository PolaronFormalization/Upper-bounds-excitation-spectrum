import ExcitationUpperBound.Analysis.CoordinateDerivativeWords
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const
noncomputable section
open Filter
open scoped Topology
namespace Spatial.Analysis
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem coordinateWordDerivative_eventuallyEq
    {f g : Spatial.EuclideanSpace3 → F} {x : Spatial.EuclideanSpace3}
    (he : f =ᶠ[𝓝 x] g) (w : List (Fin 3)) :
    coordinateWordDerivative w f =ᶠ[𝓝 x] coordinateWordDerivative w g := by
  induction w with
  | nil => exact he
  | cons j w ih =>
    have hd := ih.fderiv (𝕜 := ℝ)
    exact hd.mono (fun y hy => congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] F => L (momentumAxis j)) hy)

theorem coordinateWordDerivative_congr_of_eventuallyEq
    {f g : Spatial.EuclideanSpace3 → F} {x : Spatial.EuclideanSpace3}
    (he : f =ᶠ[𝓝 x] g) (w : List (Fin 3)) :
    coordinateWordDerivative w f x=coordinateWordDerivative w g x :=
  (coordinateWordDerivative_eventuallyEq he w).self_of_nhds

end Spatial.Analysis
