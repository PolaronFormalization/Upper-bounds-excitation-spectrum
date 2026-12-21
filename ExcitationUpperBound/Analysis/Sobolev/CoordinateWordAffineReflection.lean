import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordLinearMap
noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

theorem coordinateWordDerivative_sub_left
    (f : Spatial.EuclideanSpace3 → ℝ) (hf : ContDiff ℝ ∞ f)
    (y : Spatial.EuclideanSpace3) (w : List (Fin 3)) :
    coordinateWordDerivative w (fun x => f (y-x))=fun x =>
      (-1:ℝ)^w.length*coordinateWordDerivative w f (y-x) := by
  induction w with
  | nil =>
    simp only [coordinateWordDerivative,List.map_nil,ContDiff.directionWordDerivative,
      List.length_nil,pow_zero,one_mul]
  | cons j w ih =>
    let g := coordinateWordDerivative w f
    have hg : ContDiff ℝ ∞ g := coordinateWordDerivative_contDiff_infty f hf w
    change (fun x => fderiv ℝ (coordinateWordDerivative w (fun x => f (y-x))) x (momentumAxis j))=_
    rw [ih]
    funext x
    have hs : HasFDerivAt (fun z : Spatial.EuclideanSpace3 => y-z)
        (-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3) x := (hasFDerivAt_id x).const_sub y
    have hd := (((hg.differentiable (by simp)) (y-x)).hasFDerivAt.comp x hs).const_smul ((-1:ℝ)^w.length)
    have he : fderiv ℝ (fun z => (-1:ℝ)^w.length*g (y-z)) x=
        ((-1:ℝ)^w.length) • (fderiv ℝ g (y-x)).comp (-ContinuousLinearMap.id ℝ _) := by
      convert hd.fderiv using 1 <;> rfl
    change fderiv ℝ (fun z => (-1:ℝ)^w.length*g (y-z)) x (momentumAxis j)=
      (-1:ℝ)^(j::w).length*fderiv ℝ g (y-x) (momentumAxis j)
    rw [he,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.neg_apply,ContinuousLinearMap.id_apply,map_neg,smul_eq_mul,List.length_cons,pow_succ]
    ring

end Spatial.Analysis
