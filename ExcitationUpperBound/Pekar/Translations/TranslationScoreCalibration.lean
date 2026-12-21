import ExcitationUpperBound.Pekar.Translations.TranslationScoreDerivativeDensity
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

theorem pekarTranslationScore_derivative_calibration (i j : Fin 3) :
    (∫ y, coordinateWordDerivative [j] (pekarTranslationScore i) y*
      (pekarFieldConvolutionRepresentative y)^2) = if i=j then 1 else 0 := by
  rw [pekarTranslationScore_density_ibp,integral_pekarTranslationScore_field_first]
  by_cases hij : i=j
  · simp only [if_pos hij]
    field_simp [ne_of_gt pekarFieldTranslationGramConstant_pos]
    <;> ring
  · simp only [if_neg hij]
    norm_num

theorem pekarTranslationScore_sum_sq_calibration :
    (∫ y, (∑ i : Fin 3, (pekarTranslationScore i y)^2)*(pekarFieldConvolutionRepresentative y)^2) =
      3/(4*pekarFieldTranslationGramConstant) := by
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_pekarTranslationScore_sq_density i)]
  simp only [integral_pekarTranslationScore_sq_density,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Spatial.Analysis
