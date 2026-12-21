import ExcitationUpperBound.Pekar.ReferenceDensityMeasure
import ExcitationUpperBound.Pekar.Translations.TranslationScoreCalibration
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

private theorem pekarReferenceWeight_measurable :
    Measurable (fun y => ENNReal.ofReal ((pekarFieldConvolutionRepresentative y)^2)) :=
  ENNReal.measurable_ofReal.comp (pekarFieldConvolutionRepresentative_contDiff.continuous.measurable.pow_const 2)

theorem integrable_pekarReferenceMeasure_iff (g : Spatial.EuclideanSpace3 → ℝ) :
    Integrable g (fieldDensityMeasure pekarChosenField) ↔
      Integrable (fun y => g y*(pekarFieldConvolutionRepresentative y)^2) volume := by
  rw [pekarReferenceMeasure_eq_withDensity,
    integrable_withDensity_iff_integrable_smul' pekarReferenceWeight_measurable
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have he : (fun y => (ENNReal.ofReal ((pekarFieldConvolutionRepresentative y)^2)).toReal • g y) =
      fun y => g y*(pekarFieldConvolutionRepresentative y)^2 := by
    funext y
    rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]
  rw [he]

theorem integral_pekarReferenceMeasure (g : Spatial.EuclideanSpace3 → ℝ) :
    (∫ y, g y ∂fieldDensityMeasure pekarChosenField) =
      ∫ y, g y*(pekarFieldConvolutionRepresentative y)^2 := by
  rw [pekarReferenceMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul pekarReferenceWeight_measurable
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]

end Spatial.Analysis
