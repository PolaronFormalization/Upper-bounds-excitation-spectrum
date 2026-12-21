import ExcitationUpperBound.Pekar.Translations.TranslationScoreIntegrals
import ExcitationUpperBound.Pekar.Translations.TranslationScoreBounds
import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordSquareDerivative
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

theorem integrable_pekarField_square :
    Integrable (fun y => (pekarFieldConvolutionRepresentative y)^2) volume := by
  have h := integrable_pekarField_word_mul [] []
  change Integrable (fun y => pekarFieldConvolutionRepresentative y*pekarFieldConvolutionRepresentative y) volume at h
  simpa only [pow_two] using h

theorem integrable_pekarTranslationScore_first_density (i j : Fin 3) :
    Integrable (fun y => coordinateWordDerivative [j] (pekarTranslationScore i) y*
      (pekarFieldConvolutionRepresentative y)^2) volume := by
  obtain ⟨B,_,hb⟩ := pekarTranslationScore_word_bounded i [j] (by simp)
  have hi := integrable_pekarField_square.const_mul B
  apply hi.mono'
    (((coordinateWordDerivative_contDiff_infty _ (pekarTranslationScore_contDiff i) [j]).continuous).mul
      (pekarFieldConvolutionRepresentative_contDiff.continuous.pow 2)).aestronglyMeasurable
  filter_upwards [] with y
  change ‖coordinateWordDerivative [j] (pekarTranslationScore i) y*(pekarFieldConvolutionRepresentative y)^2‖ ≤ B*(pekarFieldConvolutionRepresentative y)^2
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hb y) (sq_nonneg _)

theorem integrable_pekarTranslationScore_density_first (i j : Fin 3) :
    Integrable (fun y => pekarTranslationScore i y*
      coordinateWordDerivative [j] (fun x => (pekarFieldConvolutionRepresentative x)^2) y) volume := by
  apply ((integrable_pekarTranslationScore_field_first i j).const_mul 2).congr
  filter_upwards [] with y
  rw [coordinateWordDerivative_single_square _ pekarFieldConvolutionRepresentative_contDiff j y]
  ring

/-- All three L1 premises of native global IBP are proved above; no boundary
limit or calibration equation is assumed. -/
theorem pekarTranslationScore_density_ibp (i j : Fin 3) :
    (∫ y, coordinateWordDerivative [j] (pekarTranslationScore i) y*
      (pekarFieldConvolutionRepresentative y)^2) =
      -2*(∫ y, pekarTranslationScore i y*pekarFieldConvolutionRepresentative y*
        coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y) := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_pekarTranslationScore_first_density i j)
    (integrable_pekarTranslationScore_density_first i j)
    (integrable_pekarTranslationScore_density i)
    (fun y _ => ((pekarTranslationScore_contDiff i).differentiable (by simp)) y)
    (fun y _ => ((pekarFieldConvolutionRepresentative_contDiff.pow 2).differentiable (by simp)) y)
  have he : (∫ y, pekarTranslationScore i y*
      coordinateWordDerivative [j] (fun x => (pekarFieldConvolutionRepresentative x)^2) y) =
      -(∫ y, coordinateWordDerivative [j] (pekarTranslationScore i) y*
        (pekarFieldConvolutionRepresentative y)^2) := by
    convert h using 1 <;> rfl
  have hs : (∫ y, pekarTranslationScore i y*
      coordinateWordDerivative [j] (fun x => (pekarFieldConvolutionRepresentative x)^2) y) =
      2*(∫ y, pekarTranslationScore i y*pekarFieldConvolutionRepresentative y*
        coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y) := by
    calc
      _ = ∫ y, 2*(pekarTranslationScore i y*pekarFieldConvolutionRepresentative y*
          coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y) := by
        apply integral_congr_ae
        filter_upwards [] with y
        rw [coordinateWordDerivative_single_square _ pekarFieldConvolutionRepresentative_contDiff j y]
        ring
      _ = _ := integral_const_mul _ _
  rw [hs] at he
  linarith only [he]

end Spatial.Analysis
