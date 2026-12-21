import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordLinearMap
import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordLocalCongruence
import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordStructure
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

theorem compact_coordinate_ibp_real (f g : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hcf : HasCompactSupport f) (j : Fin 3) :
    (∫ x, g x*fderiv ℝ f x (momentumAxis j))= -(∫ x, fderiv ℝ g x (momentumAxis j)*f x) := by
  have hDf : Continuous (fun x => fderiv ℝ f x (momentumAxis j)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDg : Continuous (fun x => fderiv ℝ g x (momentumAxis j)) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : Integrable (fun x => fderiv ℝ g x (momentumAxis j)*f x) volume :=
    (hDg.mul hf.continuous).integrable_of_hasCompactSupport hcf.mul_left
  have h2 : Integrable (fun x => g x*fderiv ℝ f x (momentumAxis j)) volume :=
    (hg.continuous.mul hDf).integrable_of_hasCompactSupport (hcf.fderiv_apply ℝ (momentumAxis j)).mul_left
  have h0 : Integrable (fun x => g x*f x) volume :=
    (hg.continuous.mul hf.continuous).integrable_of_hasCompactSupport hcf.mul_left
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h0
    (fun x _ => (hg.differentiable (by simp)) x) (fun x _ => (hf.differentiable (by simp)) x)

/-- The reverse word and sign are literal; only the density factor is compact. -/
theorem compact_word_ibp_real (f g : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hcf : HasCompactSupport f) (w : List (Fin 3)) :
    (∫ x, g x*coordinateWordDerivative w f x)=
      (-1:ℝ)^w.length*(∫ x, coordinateWordDerivative w.reverse g x*f x) := by
  induction w generalizing g with
  | nil =>
    simp only [coordinateWordDerivative,List.map_nil,ContDiff.directionWordDerivative,
      List.length_nil,List.reverse_nil,pow_zero,one_mul]
  | cons j w ih =>
    let g' := coordinateWordDerivative [j] g
    have hg' : ContDiff ℝ ∞ g' := coordinateWordDerivative_contDiff_infty g hg [j]
    change (∫ x, g x*fderiv ℝ (coordinateWordDerivative w f) x (momentumAxis j))=_
    calc
      _ = -(∫ x, g' x*coordinateWordDerivative w f x) :=
        compact_coordinate_ibp_real (coordinateWordDerivative w f) g
          (coordinateWordDerivative_contDiff_infty f hf w) hg
          (coordinateWordDerivative_hasCompactSupport f hcf w) j
      _ = -((-1:ℝ)^w.length*(∫ x, coordinateWordDerivative w.reverse g' x*f x)) := congrArg Neg.neg (ih g' hg')
      _ = _ := by
        rw [List.length_cons,List.reverse_cons,coordinateWordDerivative_append,pow_succ]
        dsimp only [g']
        ring

end Spatial.Analysis
