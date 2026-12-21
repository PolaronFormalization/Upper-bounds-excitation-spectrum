import ExcitationUpperBound.Pekar.NearDensityTransfer
import ExcitationUpperBound.Pekar.FarDensityWordDomains
import ExcitationUpperBound.Pekar.Field.FieldConvolutionSmoothness
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem pekarField_word_cutoff_split (R : ℝ) (hR : 1 ≤ R)
    (y : Spatial.EuclideanSpace3) (hy : 4*R ≤ ‖y‖) (w : List (Fin 3)) :
    coordinateWordDerivative w pekarFieldConvolutionRepresentative y =
      (∫ x, rieszKernelOne (y-x)*coordinateWordDerivative w (pekarNearDensity R) x)+
      rieszBoundedDensityConvolution (coordinateWordDerivative w (pekarFarDensity R)) y := by
  rw [pekarFieldConvolutionRepresentative_word]
  change rieszBoundedDensityConvolution (coordinateWordDerivative w pekarSmoothDensity) y = _
  rw [rieszBoundedDensityConvolution_electronIntegral,rieszBoundedDensityConvolution_electronIntegral]
  have hn := (pekarNearDensity_word_transfer R (lt_of_lt_of_le zero_lt_one hR) y hy w).1
  have hf := integrable_pekarFarDensity_word_electronIntegrand R hR w y
  rw [← integral_add hn hf]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [pekarSmoothDensity_word_split R w x,mul_add]

end Spatial.Analysis
