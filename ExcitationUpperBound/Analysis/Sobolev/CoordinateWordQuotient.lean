import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordLinearMap
import Mathlib.Analysis.Calculus.Deriv.Inv
noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

theorem coordinateWordDerivative_single_mul (f g : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    coordinateWordDerivative [j] (fun y => f y*g y) x =
      coordinateWordDerivative [j] f x*g x+f x*coordinateWordDerivative [j] g x := by
  change fderiv ℝ (fun y => f y*g y) x (momentumAxis j)=_
  rw [fderiv_fun_mul ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change f x * fderiv ℝ g x (momentumAxis j)+g x*fderiv ℝ f x (momentumAxis j)=
    fderiv ℝ f x (momentumAxis j)*g x+f x*fderiv ℝ g x (momentumAxis j)
  ring

theorem coordinateWordDerivative_single_inv {x : Spatial.EuclideanSpace3} (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : ContDiff ℝ ∞ g) (hx : g x ≠ 0) (j : Fin 3) :
    coordinateWordDerivative [j] (fun y => (g y)⁻¹) x =
      -coordinateWordDerivative [j] g x/(g x)^2 := by
  have hd := (hasFDerivAt_inv' (𝕜 := ℝ) hx).comp x
    (((hg.differentiable (by simp)) x).hasFDerivAt)
  have he := congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℝ => L (momentumAxis j)) hd.fderiv
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mulLeftRight_apply,Function.comp_def] at he
  change fderiv ℝ (fun y => (g y)⁻¹) x (momentumAxis j)=_
  rw [he]
  change -((g x)⁻¹ * fderiv ℝ g x (momentumAxis j) * (g x)⁻¹) =
    -fderiv ℝ g x (momentumAxis j)/(g x)^2
  field_simp [hx]
  <;> ring

theorem coordinateWordDerivative_single_div (f g : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hgz : ∀ x, g x ≠ 0)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    coordinateWordDerivative [j] (fun y => f y/g y) x =
      coordinateWordDerivative [j] f x/g x-f x*coordinateWordDerivative [j] g x/(g x)^2 := by
  have hgi : ContDiff ℝ ∞ (fun y => (g y)⁻¹) := hg.inv hgz
  simp_rw [div_eq_mul_inv]
  rw [coordinateWordDerivative_single_mul f (fun y => (g y)⁻¹) hf hgi j x,
    coordinateWordDerivative_single_inv g hg (hgz x) j]
  ring

end Spatial.Analysis
