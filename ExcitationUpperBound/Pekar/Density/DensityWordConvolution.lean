import ExcitationUpperBound.Pekar.Field.FieldConvolutionRepresentative
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- Actual ordinary convolutions of density derivatives. The identification as
field derivatives is a separate obligation. -/
def pekarDensityWordConvolution (w : List (Fin 3)) (y : Spatial.EuclideanSpace3) : ℝ :=
  rieszBoundedDensityConvolution (coordinateWordDerivative w pekarSmoothDensity) y

theorem pekarDensityWordConvolution_nil : pekarDensityWordConvolution []=pekarFieldConvolutionRepresentative := rfl

theorem integrable_pekarDensityWordConvolution_integrand (w : List (Fin 3)) (y : Spatial.EuclideanSpace3) :
    Integrable (fun z => rieszKernelOne z*coordinateWordDerivative w pekarSmoothDensity (y-z)) volume := by
  obtain ⟨A,_,hA⟩ := pekarSmoothDensity_word_bounded w
  apply integrable_rieszBoundedDensityConvolution _ (integrable_pekarSmoothDensity_word w) A
  intro x
  simpa only [Real.norm_eq_abs] using hA x

theorem pekarDensityWordConvolution_bounded (w : List (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |pekarDensityWordConvolution w y| ≤ C := by
  obtain ⟨A,hA,hbound⟩ := pekarSmoothDensity_word_bounded w
  let C := A*rieszNearKernelNormMass+(1/(2*Real.pi^2))*
    (∫ x, ‖coordinateWordDerivative w pekarSmoothDensity x‖)
  have hnear := rieszNearKernelNormMass_nonneg
  have hint : 0 ≤ ∫ x, ‖coordinateWordDerivative w pekarSmoothDensity x‖ := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨C,by dsimp only [C]; exact add_nonneg (mul_nonneg hA hnear) (mul_nonneg (by positivity) hint),?_⟩
  intro y
  have hρA : ∀ x, |coordinateWordDerivative w pekarSmoothDensity x| ≤ A := by
    intro x
    simpa only [Real.norm_eq_abs] using hbound x
  have hb := rieszBoundedDensityConvolution_bound (coordinateWordDerivative w pekarSmoothDensity)
    (integrable_pekarSmoothDensity_word w) A hρA y
  change ‖pekarDensityWordConvolution w y‖ ≤ C at hb
  simpa only [Real.norm_eq_abs] using hb

end Spatial.Analysis
