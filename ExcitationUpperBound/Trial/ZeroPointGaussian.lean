import ExcitationUpperBound.Analysis.Gaussian.GaussianSecondMoment
import ExcitationUpperBound.Trial.Gaussian.GaussianNormalization

/-! Exact Gaussian evaluation of the three translation-vacuum directions. -/

noncomputable section

namespace Spatial

open MeasureTheory

/-- The second moment with the actual Pekar Gaussian coefficient. -/
theorem pekarGaussianMoment_two :
    2 * pekarGaussianCoefficient * gaussianMoment (V := Spatial.EuclideanSpace3) 2
      pekarGaussianCoefficient = 3 * pekarGaussianNormalization := by
  simpa [Spatial.EuclideanSpace3, pekarGaussianMoment_zero] using
    gaussianMoment_two_identity (V := Spatial.EuclideanSpace3) pekarGaussianCoefficient_pos

/-- The three translational vacuum modes contribute exactly minus three
halves at order α⁻², multiplied by the physical projection normalization. -/
theorem pekarTranslationVacuumGaussian_integral {α : ℝ} (hα : 0 < α) :
    (∫ y : Spatial.EuclideanSpace3, (-pekarGaussianCoefficient * ‖y‖^2) *
      Real.exp (-pekarGaussianCoefficient * α^2 * ‖y‖^2)) =
      (-3 / (2 * α^2)) * (pekarGaussianNormalization / α^3) := by
  have hs := gaussianMoment_scaled (V := Spatial.EuclideanSpace3) 2
    pekarGaussianCoefficient_pos hα
  have hm := pekarGaussianMoment_two
  have hα0 : α ≠ 0 := ne_of_gt hα
  rw [show (fun y : Spatial.EuclideanSpace3 => (-pekarGaussianCoefficient * ‖y‖^2) *
      Real.exp (-pekarGaussianCoefficient * α^2 * ‖y‖^2)) =
      (fun y => (-pekarGaussianCoefficient) *
        (‖y‖^2 * Real.exp (-pekarGaussianCoefficient * α^2 * ‖y‖^2))) by
        funext y; ring, integral_const_mul, hs]
  simp only [Spatial.EuclideanSpace3, finrank_euclideanSpace_fin, Nat.reduceAdd]
  field_simp
  nlinarith only [hm]

end Spatial
