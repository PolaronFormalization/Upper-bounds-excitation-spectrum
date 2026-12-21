import ExcitationUpperBound.Pekar.Translations.TranslationScores
import ExcitationUpperBound.Analysis.LogarithmicDerivativeSecond
noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

theorem pekarTranslationScore_eq_scaled_log (i : Fin 3) :
    pekarTranslationScore i = fun y => -(2*pekarFieldTranslationGramConstant)⁻¹ *
      coordinateLogarithmicDerivative pekarFieldConvolutionRepresentative i y := by
  funext y
  dsimp only [pekarTranslationScore,coordinateLogarithmicDerivative]
  field_simp [ne_of_gt pekarFieldTranslationGramConstant_pos,ne_of_gt (pekarFieldConvolutionRepresentative_pos y)]
  <;> ring

theorem pekarTranslationScore_word (i : Fin 3) (w : List (Fin 3)) :
    coordinateWordDerivative w (pekarTranslationScore i) = fun y =>
      -(2*pekarFieldTranslationGramConstant)⁻¹ *
        coordinateWordDerivative w (coordinateLogarithmicDerivative pekarFieldConvolutionRepresentative i) y := by
  let L : ℝ →L[ℝ] ℝ := -(2*pekarFieldTranslationGramConstant)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hlog : ContDiff ℝ ∞ (coordinateLogarithmicDerivative pekarFieldConvolutionRepresentative i) :=
    coordinateLogarithmicDerivative_contDiff _ pekarFieldConvolutionRepresentative_contDiff
      (fun y => ne_of_gt (pekarFieldConvolutionRepresentative_pos y)) i
  have he : pekarTranslationScore i=fun y => L (coordinateLogarithmicDerivative pekarFieldConvolutionRepresentative i y) := by
    rw [pekarTranslationScore_eq_scaled_log]
    rfl
  rw [he,coordinateWordDerivative_clm L _ hlog w]
  rfl

end Spatial.Analysis
