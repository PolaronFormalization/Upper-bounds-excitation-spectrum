import StrongCoupling.Spatial.Probability.FiniteBoundedLipschitzDistance
import ExcitationUpperBound.Pekar.Field.FieldConvolutionRepresentative
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

/-- The source reference is the ORIGINAL unnormalized field density. -/
theorem pekarReferenceMeasure_eq_withDensity :
    fieldDensityMeasure pekarChosenField = volume.withDensity
      (fun y => ENNReal.ofReal ((pekarFieldConvolutionRepresentative y)^2)) := by
  rw [fieldDensityMeasure]
  apply withDensity_congr_ae
  filter_upwards [pekarChosenField_ae_convolution] with y hy
  rw [hy,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end Spatial.Analysis
