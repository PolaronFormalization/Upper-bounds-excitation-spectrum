import ExcitationUpperBound.Pekar.Density.DensityWordConvolution
import ExcitationUpperBound.Analysis.Riesz.RieszExponentialContinuity
noncomputable section
namespace Spatial.Analysis

theorem continuous_pekarDensityWordConvolution (w : List (Fin 3)) :
    Continuous (pekarDensityWordConvolution w) := by
  obtain ⟨a,ha,hall⟩ := exists_pekarSmoothDensity_word_exp_bounds
  obtain ⟨B,hB,hbound⟩ := hall w
  apply continuous_rieszBoundedDensityConvolution_of_exp (coordinateWordDerivative w pekarSmoothDensity)
    (coordinateWordDerivative_contDiff_infty pekarSmoothDensity pekarSmoothDensity_contDiff w).continuous ha hB
  intro x
  simpa only [Real.norm_eq_abs] using hbound x

theorem continuous_pekarFieldConvolutionRepresentative : Continuous pekarFieldConvolutionRepresentative := by
  simpa only [pekarDensityWordConvolution_nil] using continuous_pekarDensityWordConvolution []

end Spatial.Analysis
