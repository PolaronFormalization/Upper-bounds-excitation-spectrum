import ExcitationUpperBound.Analysis.Riesz.RieszBoundedDensityConvolution
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem rieszBoundedDensityConvolution_electronIntegral (ρ : Spatial.EuclideanSpace3 → ℝ)
    (y : Spatial.EuclideanSpace3) :
    rieszBoundedDensityConvolution ρ y=∫ x, rieszKernelOne (y-x)*ρ x := by
  have he := ((volume : Measure Spatial.EuclideanSpace3).measurePreserving_sub_left y).integral_comp
    (Homeomorph.subLeft y).measurableEmbedding (fun x => rieszKernelOne (y-x)*ρ x)
  simpa only [sub_sub_cancel,rieszBoundedDensityConvolution] using he

theorem integrable_rieszBoundedDensity_electronIntegrand
    (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : Integrable ρ volume)
    (A : ℝ) (hA : ∀ x, |ρ x| ≤ A) (y : Spatial.EuclideanSpace3) :
    Integrable (fun x => rieszKernelOne (y-x)*ρ x) volume := by
  have hi := integrable_rieszBoundedDensityConvolution ρ hρ A hA y
  have he := ((volume : Measure Spatial.EuclideanSpace3).measurePreserving_sub_left y).integrable_comp_of_integrable hi
  simpa only [Function.comp_def,sub_sub_cancel] using he

end Spatial.Analysis
