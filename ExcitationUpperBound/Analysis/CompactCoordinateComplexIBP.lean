import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordLinearMap
import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordLocalCongruence
import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordStructure
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

theorem compact_coordinate_ibp_complex (f g : Spatial.EuclideanSpace3 → ℂ)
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

end Spatial.Analysis
