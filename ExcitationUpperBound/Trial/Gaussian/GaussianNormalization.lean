import ExcitationUpperBound.Analysis.Gaussian.GaussianMoments
import ExcitationUpperBound.Trial.Momentum.MomentumDressing

/-!
# The Gaussian normalization of the Pekar trial scale

This is the exact reference Gaussian integral. The separate physical Gram
estimate must still compare the actual trial map against this coefficient.
-/

noncomputable section

open MeasureTheory

namespace Spatial

/-- The positive coefficient multiplying `α⁻³` in the reference Gaussian. -/
def pekarGaussianNormalization : ℝ :=
  (Real.pi / pekarGaussianCoefficient) ^ (3 / 2 : ℝ)

theorem pekarGaussianNormalization_pos : 0 < pekarGaussianNormalization :=
  Real.rpow_pos_of_pos (div_pos Real.pi_pos pekarGaussianCoefficient_pos) _

theorem pekarGaussianMoment_zero :
    gaussianMoment (V := Spatial.EuclideanSpace3) 0 pekarGaussianCoefficient =
      pekarGaussianNormalization := by
  simpa [Spatial.EuclideanSpace3, pekarGaussianNormalization] using
    gaussianMoment_zero (V := Spatial.EuclideanSpace3) pekarGaussianCoefficient_pos

/-- Exact reference normalization, with the spatial dimension fixed to three. -/
theorem pekarGaussian_integral (α : ℝ) (hα : 0 < α) :
    (∫ y : Spatial.EuclideanSpace3,
      Real.exp (-pekarGaussianCoefficient * α ^ 2 * ‖y‖ ^ 2)) =
        pekarGaussianNormalization / α ^ 3 := by
  have h := gaussianMoment_scaled (V := Spatial.EuclideanSpace3) 0
    pekarGaussianCoefficient_pos hα
  simpa [Spatial.EuclideanSpace3, pekarGaussianMoment_zero, div_eq_mul_inv, mul_comm] using h

end Spatial
