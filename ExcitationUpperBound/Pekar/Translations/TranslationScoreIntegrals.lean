import ExcitationUpperBound.Pekar.Field.FieldWordPairing
import ExcitationUpperBound.Pekar.Translations.TranslationScoreCancellation
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

theorem integrable_pekarTranslationScore_density (i : Fin 3) :
    Integrable (fun y => pekarTranslationScore i y*(pekarFieldConvolutionRepresentative y)^2) volume := by
  have h := (integrable_pekarField_word_mul [i] []).neg.div_const (2*pekarFieldTranslationGramConstant)
  apply h.congr
  filter_upwards [] with y
  exact (pekarTranslationScore_density i y).symm

theorem integral_pekarTranslationScore_density_zero (i : Fin 3) :
    (∫ y, pekarTranslationScore i y*(pekarFieldConvolutionRepresentative y)^2)=0 := by
  have hzero : (∫ y, coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y*
      pekarFieldConvolutionRepresentative y)=0 := by
    calc
      _ = ∫ y, pekarFieldConvolutionRepresentative y*coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y := by
        apply integral_congr_ae
        filter_upwards [] with y
        exact mul_comm _ _
      _ = 0 := integral_pekarField_times_first_zero i
  calc
    _ = ∫ y, -(coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y*
        pekarFieldConvolutionRepresentative y)/(2*pekarFieldTranslationGramConstant) := by
      apply integral_congr_ae
      exact Eventually.of_forall (pekarTranslationScore_density i)
    _ = -(∫ y, coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y*
        pekarFieldConvolutionRepresentative y)/(2*pekarFieldTranslationGramConstant) := by
      rw [integral_div,integral_neg]
    _ = 0 := by rw [hzero,neg_zero,zero_div]

theorem integrable_pekarTranslationScore_field_first (i j : Fin 3) :
    Integrable (fun y => pekarTranslationScore i y*pekarFieldConvolutionRepresentative y*
      coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y) volume := by
  have h := (integrable_pekarField_word_mul [i] [j]).neg.div_const (2*pekarFieldTranslationGramConstant)
  apply h.congr
  filter_upwards [] with y
  exact (pekarTranslationScore_field_first i j y).symm

theorem integral_pekarTranslationScore_field_first (i j : Fin 3) :
    (∫ y, pekarTranslationScore i y*pekarFieldConvolutionRepresentative y*
      coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y) =
      -(if i=j then pekarFieldTranslationGramConstant else 0)/(2*pekarFieldTranslationGramConstant) := by
  calc
    _ = ∫ y, -(coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y*
        coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y)/(2*pekarFieldTranslationGramConstant) := by
      apply integral_congr_ae
      exact Eventually.of_forall (pekarTranslationScore_field_first i j)
    _ = _ := by rw [integral_div,integral_neg,integral_pekarField_first_product]

theorem integrable_pekarTranslationScore_sq_density (i : Fin 3) :
    Integrable (fun y => (pekarTranslationScore i y)^2*(pekarFieldConvolutionRepresentative y)^2) volume := by
  have hi : Integrable (fun y => (coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y)^2) volume := by
    simpa only [pow_two] using integrable_pekarField_word_mul [i] [i]
  apply (hi.div_const (4*pekarFieldTranslationGramConstant^2)).congr
  filter_upwards [] with y
  exact (pekarTranslationScore_sq_density i y).symm

theorem integral_pekarTranslationScore_sq_density (i : Fin 3) :
    (∫ y, (pekarTranslationScore i y)^2*(pekarFieldConvolutionRepresentative y)^2) =
      1/(4*pekarFieldTranslationGramConstant) := by
  calc
    _ = ∫ y, (coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y)^2/
        (4*pekarFieldTranslationGramConstant^2) := by
      apply integral_congr_ae
      exact Eventually.of_forall (pekarTranslationScore_sq_density i)
    _ = (∫ y, coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y*
        coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y)/(4*pekarFieldTranslationGramConstant^2) := by
      rw [integral_div]
      simp only [pow_two]
    _ = _ := by
      rw [integral_pekarField_first_product,if_pos rfl]
      field_simp [ne_of_gt pekarFieldTranslationGramConstant_pos]

end Spatial.Analysis
