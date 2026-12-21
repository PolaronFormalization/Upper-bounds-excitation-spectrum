import ExcitationUpperBound.Pekar.Field.FieldSquareLipschitz
import ExcitationUpperBound.Pekar.ReferenceDensityMeasure
import ExcitationUpperBound.Analysis.BoundedLipschitzParameterShift
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem integrable_pekarFieldSquareValue : Integrable pekarFieldSquareValue (volume : Measure Spatial.EuclideanSpace3) := by
  change Integrable (fun y => (pekarFieldConvolutionRepresentative y)^2) (volume : Measure Spatial.EuclideanSpace3)
  have hi := memLp_pekarFieldConvolutionRepresentative_complex.integrable_norm_pow (p := 2) (by norm_num)
  simpa only [pekarFieldSquareValue,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hi

theorem integrable_pekarField_fourth :
    Integrable (fun y => (pekarFieldConvolutionRepresentative y)^4) (volume : Measure Spatial.EuclideanSpace3) := by
  obtain ⟨A,L,hA,_⟩ := pekarFieldSquareValue_bounded_lipschitz
  apply (integrable_pekarFieldSquareValue.const_mul (A:ℝ)).mono'
    ((pekarFieldConvolutionRepresentative_contDiff.continuous.pow 4).aestronglyMeasurable)
  filter_upwards [] with y
  change ‖(pekarFieldConvolutionRepresentative y)^4‖ ≤ (A:ℝ)*(pekarFieldConvolutionRepresentative y)^2
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (pekarFieldConvolutionRepresentative y)^4)]
  have hb : (pekarFieldConvolutionRepresentative y)^2 ≤ (A:ℝ) :=
    (le_abs_self (pekarFieldSquareValue y)).trans (hA y)
  change (pekarFieldConvolutionRepresentative y)^4 ≤ (A:ℝ)*(pekarFieldConvolutionRepresentative y)^2
  nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (pekarFieldConvolutionRepresentative y))]

theorem integral_pekarFieldSquareValue_reference :
    (∫ y, pekarFieldSquareValue y ∂fieldDensityMeasure pekarChosenField) =
      ∫ y, (pekarFieldConvolutionRepresentative y)^4 ∂volume := by
  rw [pekarReferenceMeasure_eq_withDensity]
  have hm : AEMeasurable (fun y => ENNReal.ofReal ((pekarFieldConvolutionRepresentative y)^2)) volume :=
    (pekarFieldConvolutionRepresentative_contDiff.continuous.measurable.pow_const 2).ennreal_ofReal.aemeasurable
  have he := integral_withDensity_eq_integral_toReal_smul₀ hm
    (ae_of_all volume (fun _ => ENNReal.ofReal_lt_top)) pekarFieldSquareValue
  refine he.trans ?_
  apply integral_congr_ae
  filter_upwards [] with y
  rw [ENNReal.toReal_ofReal (sq_nonneg _)]
  change (pekarFieldConvolutionRepresentative y)^2*(pekarFieldConvolutionRepresentative y)^2 =
    (pekarFieldConvolutionRepresentative y)^4
  ring

end Spatial.Analysis
