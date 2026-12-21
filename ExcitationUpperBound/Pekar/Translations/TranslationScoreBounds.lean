import ExcitationUpperBound.Pekar.Translations.TranslationScoreWords
import ExcitationUpperBound.Pekar.LogarithmicDerivativeBounds
noncomputable section
namespace Spatial.Analysis

theorem pekarLogarithmicDerivative_short_word_bounded (i : Fin 3) (w : List (Fin 3)) (hw : w.length ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y,
      |coordinateWordDerivative w (coordinateLogarithmicDerivative pekarFieldConvolutionRepresentative i) y| ≤ C := by
  cases w with
  | nil => exact pekarLogarithmicDerivative_bounded i
  | cons j w =>
    cases w with
    | nil => exact pekarLogarithmicDerivative_first_bounded i j
    | cons k w =>
      cases w with
      | nil => exact pekarLogarithmicDerivative_second_bounded i k j
      | cons l w => simp only [List.length_cons] at hw; omega

theorem pekarTranslationScore_word_bounded (i : Fin 3) (w : List (Fin 3)) (hw : w.length ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |coordinateWordDerivative w (pekarTranslationScore i) y| ≤ C := by
  obtain ⟨B,hB,hb⟩ := pekarLogarithmicDerivative_short_word_bounded i w hw
  let c : ℝ := -(2*pekarFieldTranslationGramConstant)⁻¹
  refine ⟨|c| *B,mul_nonneg (abs_nonneg c) hB,?_⟩
  intro y
  rw [pekarTranslationScore_word]
  change |c * coordinateWordDerivative w (coordinateLogarithmicDerivative pekarFieldConvolutionRepresentative i) y| ≤ |c| *B
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg c)

end Spatial.Analysis
