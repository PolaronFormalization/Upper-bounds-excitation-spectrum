import ExcitationUpperBound.Analysis.CoordinateDerivativeWords
import Mathlib.Analysis.Calculus.ContDiff.Operations
noncomputable section
open scoped ContDiff
namespace Spatial.Analysis
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem coordinateWordDerivative_contDiff_infty (f : Spatial.EuclideanSpace3 → F)
    (hf : ContDiff ℝ ∞ f) (w : List (Fin 3)) : ContDiff ℝ ∞ (coordinateWordDerivative w f) := by
  induction w with
  | nil => exact hf
  | cons j w ih =>
    exact ((contDiff_infty_iff_fderiv.mp ih).2).clm_apply contDiff_const

theorem coordinateWordDerivative_clm (L : F →L[ℝ] G) (f : Spatial.EuclideanSpace3 → F)
    (hf : ContDiff ℝ ∞ f) (w : List (Fin 3)) :
    coordinateWordDerivative w (fun x => L (f x))=fun x => L (coordinateWordDerivative w f x) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    change (fun x => fderiv ℝ (coordinateWordDerivative w (fun x => L (f x))) x (momentumAxis j))=_
    rw [ih]
    funext x
    have hd := L.hasFDerivAt.comp x
      (((coordinateWordDerivative_contDiff_infty f hf w).differentiable (by simp) x).hasFDerivAt)
    have he := congrArg (fun D : Spatial.EuclideanSpace3 →L[ℝ] G => D (momentumAxis j)) hd.fderiv
    simp only [ContinuousLinearMap.comp_apply] at he
    convert he using 1 <;> rfl

end Spatial.Analysis
