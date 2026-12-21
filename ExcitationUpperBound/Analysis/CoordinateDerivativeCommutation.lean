import ExcitationUpperBound.Analysis.CompactTestDerivatives
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Comp

noncomputable section
open scoped ContDiff
namespace ContDiffAt
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Evaluation in a constant direction commutes with differentiation of the first derivative.
Only the stated twice differentiability at the point is used. -/
lemma fderiv_directional_eq_second {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hdf (differentiableAt_const v)]
  simp

/-- Mixed ordinary real directional derivatives commute under the precise `C²` hypothesis. -/
lemma mixed_directional_derivatives_comm {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w =
      fderiv ℝ (fun y => fderiv ℝ f y w) x v := by
  rw [fderiv_directional_eq_second hf v w, fderiv_directional_eq_second hf w v]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq w v

lemma iteratedFDeriv_two_swap {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    iteratedFDeriv ℝ 2 f x ![v, w] = iteratedFDeriv ℝ 2 f x ![w, v] :=
  IsSymmSndFDerivAt.iteratedFDeriv_cons (hf := hf.isSymmSndFDerivAt (by norm_num))

end ContDiffAt

namespace Spatial.Analysis

/-- The coordinate statement applies in particular to bounded `C²` calibration maps;
no boundedness or global smoothness is required for commutation. -/
lemma mixed_coordinate_derivatives_comm {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Spatial.EuclideanSpace3 → F}
    {x : Spatial.EuclideanSpace3} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    fderiv ℝ (fun y => fderiv ℝ f y (momentumAxis i)) x (momentumAxis j) =
      fderiv ℝ (fun y => fderiv ℝ f y (momentumAxis j)) x (momentumAxis i) :=
  hf.mixed_directional_derivatives_comm _ _

namespace CompactSchwartzTest

/-- The represented compact-test operators commute, with equality in the actual Schwartz subtype. -/
lemma directionalDerivative_comm (v w : Spatial.EuclideanSpace3) (f : CompactSchwartzTest) :
    directionalDerivative v (directionalDerivative w f) =
      directionalDerivative w (directionalDerivative v f) := by
  apply Subtype.ext
  ext x
  change fderiv ℝ (fun y => fderiv ℝ f.val y w) x v =
    fderiv ℝ (fun y => fderiv ℝ f.val y v) x w
  exact ContDiffAt.mixed_directional_derivatives_comm
    ((f.val.smooth 2).contDiffAt (x := x)) w v

lemma coordinateDerivative_comm (i j : Fin 3) (f : CompactSchwartzTest) :
    coordinateDerivative i (coordinateDerivative j f) =
      coordinateDerivative j (coordinateDerivative i f) :=
  directionalDerivative_comm (momentumAxis i) (momentumAxis j) f

/-- Swapping two coordinate directions agrees with the iterated Schwartz derivative interface. -/
lemma iteratedCoordinateDerivative_two_swap (i j : Fin 3) (f : CompactSchwartzTest) :
    iteratedCoordinateDerivative ![i, j] f = iteratedCoordinateDerivative ![j, i] f := by
  apply Subtype.ext
  ext x
  simp only [iteratedCoordinateDerivative_apply]
  have he := ContDiffAt.iteratedFDeriv_two_swap ((f.val.smooth 2).contDiffAt (x := x))
    (momentumAxis i) (momentumAxis j)
  convert he using 1 <;> congr 1 <;> ext k <;> fin_cases k <;> rfl

end CompactSchwartzTest
end Spatial.Analysis
