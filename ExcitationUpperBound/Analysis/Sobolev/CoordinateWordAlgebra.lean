import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordLinearMap
noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

theorem coordinateWordDerivative_const (c : ℝ) (w : List (Fin 3)) :
    coordinateWordDerivative w (fun _ : Spatial.EuclideanSpace3 => c)=
      fun _ => if w=[] then c else 0 := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    change (fun x => fderiv ℝ (coordinateWordDerivative w (fun _ : Spatial.EuclideanSpace3 => c)) x (momentumAxis j))=
      fun _ => 0
    rw [ih]
    funext x
    change (fderiv ℝ (Function.const Spatial.EuclideanSpace3 (if w=[] then c else 0)) x) (momentumAxis j)=0
    rw [fderiv_const]
    rfl

theorem coordinateWordDerivative_const_norm_le (c : ℝ) (w : List (Fin 3)) (x : Spatial.EuclideanSpace3) :
    ‖coordinateWordDerivative w (fun _ : Spatial.EuclideanSpace3 => c) x‖ ≤ ‖c‖ := by
  rw [coordinateWordDerivative_const]
  by_cases hw : w=[]
  · rw [if_pos hw]
  · rw [if_neg hw,norm_zero]
    exact norm_nonneg _

theorem coordinateWordDerivative_sub
    (f g : Spatial.EuclideanSpace3 → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (w : List (Fin 3)) :
    coordinateWordDerivative w (fun x => f x-g x)=fun x => coordinateWordDerivative w f x-coordinateWordDerivative w g x := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    change (fun x => fderiv ℝ (coordinateWordDerivative w (fun x => f x-g x)) x (momentumAxis j))=_
    rw [ih]
    funext x
    have hD := fderiv_sub
      (((coordinateWordDerivative_contDiff_infty f hf w).differentiable (by simp)) x)
      (((coordinateWordDerivative_contDiff_infty g hg w).differentiable (by simp)) x)
    have he := congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℝ => L (momentumAxis j)) hD
    simp only [ContinuousLinearMap.sub_apply] at he
    convert he using 1 <;> rfl

end Spatial.Analysis
