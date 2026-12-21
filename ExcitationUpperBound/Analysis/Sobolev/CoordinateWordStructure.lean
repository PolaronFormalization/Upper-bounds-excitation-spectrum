import ExcitationUpperBound.Analysis.CoordinateDerivativeWords
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const
noncomputable section
open Filter
open scoped Topology
namespace Spatial.Analysis
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem coordinateWordDerivative_append (v w : List (Fin 3)) (f : Spatial.EuclideanSpace3 → F) :
    coordinateWordDerivative (v++w) f=coordinateWordDerivative v (coordinateWordDerivative w f) := by
  induction v with
  | nil => rfl
  | cons j v ih =>
    change (fun x => fderiv ℝ (coordinateWordDerivative (v++w) f) x (momentumAxis j))=_
    rw [ih]
    rfl

theorem coordinateWordDerivative_tsupport_subset (f : Spatial.EuclideanSpace3 → F) (w : List (Fin 3)) :
    tsupport (coordinateWordDerivative w f) ⊆ tsupport f := by
  induction w with
  | nil => exact Set.Subset.rfl
  | cons j w ih =>
    change tsupport (fun x => fderiv ℝ (coordinateWordDerivative w f) x (momentumAxis j)) ⊆ tsupport f
    exact (tsupport_fderiv_apply_subset (f := coordinateWordDerivative w f) ℝ (momentumAxis j)).trans ih

theorem coordinateWordDerivative_hasCompactSupport (f : Spatial.EuclideanSpace3 → F)
    (hf : HasCompactSupport f) (w : List (Fin 3)) : HasCompactSupport (coordinateWordDerivative w f) := by
  induction w with
  | nil => exact hf
  | cons j w ih => exact ih.fderiv_apply ℝ (momentumAxis j)

end Spatial.Analysis
