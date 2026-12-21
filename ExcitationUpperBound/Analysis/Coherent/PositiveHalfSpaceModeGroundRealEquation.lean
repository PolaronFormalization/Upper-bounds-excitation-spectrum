import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfEquation
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfFormPotential

/-! Real pointwise half-space equation for the smooth strictly positive mode,
with the ordinary coordinate Laplacian and literal reflected kernel. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

private lemma halfMode_eq_ofReal_re (n : Spatial.EuclideanSpace3) :
    positiveHalfSpaceModeRepresentative n =
      (fun x => ((positiveHalfSpaceModeRepresentative n x).re : ℂ)) := by
  funext x
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using positiveHalfSpaceModeRepresentative_im n x

theorem positiveHalfSpaceMode_real_halfSpace_equation
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (x : Spatial.EuclideanSpace3) (hx : x ∈ positiveNormalHalfSpace n) :
    -pekarBarrierLaplacian
        (fun y => (positiveHalfSpaceModeRepresentative n y).re) x +
      (1 - (pekarUnitChoquardPotential x).re) *
        (positiveHalfSpaceModeRepresentative n x).re -
      (∫ y in positiveNormalHalfSpace n,
        positiveHalfSpaceModeKernel n x y *
          (positiveHalfSpaceModeRepresentative n y).re) = 0 := by
  let p : Spatial.EuclideanSpace3 → ℝ := fun y =>
    (positiveHalfSpaceModeRepresentative n y).re
  have hp : ContDiff ℝ ∞ p :=
    Complex.reCLM.contDiff.comp (positiveHalfSpaceModeRepresentative_contDiff n)
  have he := positiveHalfSpaceMode_halfSpace_equation n hn x hx
  rw [halfMode_eq_ofReal_re n,
    spatialClassicalLaplacian_ofReal p hp x] at he
  have hr := congrArg Complex.re he
  simpa only [p, Complex.sub_re, Complex.add_re, Complex.neg_re,
    Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, pekarUnitChoquardPotential_im,
    mul_zero, zero_mul,
    sub_zero, Complex.zero_re] using hr

end Spatial.Analysis
