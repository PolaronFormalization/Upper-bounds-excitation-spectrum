import ExcitationUpperBound.Pekar.Field.FieldOrdinaryDerivativeGram
import ExcitationUpperBound.Analysis.CompactWordIntegrationByParts
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem integrable_pekarField_word_mul (v w : List (Fin 3)) :
    Integrable (fun y => coordinateWordDerivative v pekarFieldConvolutionRepresentative y*
      coordinateWordDerivative w pekarFieldConvolutionRepresentative y) volume := by
  have h := L2.integrable_inner (𝕜 := ℝ) (pekarFieldOrdinaryWordL2 v) (pekarFieldOrdinaryWordL2 w)
  apply h.congr
  filter_upwards [pekarFieldOrdinaryWordL2_ae v,pekarFieldOrdinaryWordL2_ae w] with y hv hw
  rw [hv,hw,Real.inner_apply]

theorem integral_pekarField_word_mul (v w : List (Fin 3)) :
    (∫ y, coordinateWordDerivative v pekarFieldConvolutionRepresentative y*
      coordinateWordDerivative w pekarFieldConvolutionRepresentative y) =
        ⟪pekarFieldOrdinaryWordL2 v,pekarFieldOrdinaryWordL2 w⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pekarFieldOrdinaryWordL2_ae v,pekarFieldOrdinaryWordL2_ae w] with y hv hw
  rw [hv,hw,Real.inner_apply]

theorem integral_pekarField_first_product (i j : Fin 3) :
    (∫ y, coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y*
      coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y) =
        if i=j then pekarFieldTranslationGramConstant else 0 := by
  rw [integral_pekarField_word_mul,pekarFieldOrdinaryDerivative_gram]

theorem integral_pekarField_times_first_zero (i : Fin 3) :
    (∫ y, pekarFieldConvolutionRepresentative y*
      coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y)=0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_pekarField_word_mul [i] []) (integrable_pekarField_word_mul [] [i])
    (integrable_pekarField_word_mul [] [])
    (fun y _ => (pekarFieldConvolutionRepresentative_contDiff.differentiable (by simp)) y)
    (fun y _ => (pekarFieldConvolutionRepresentative_contDiff.differentiable (by simp)) y)
  have he : (∫ y, pekarFieldConvolutionRepresentative y*
      coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y) =
      -(∫ y, coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y*
        pekarFieldConvolutionRepresentative y) := by
    convert h using 1 <;> rfl
  have hc : (∫ y, pekarFieldConvolutionRepresentative y*
      coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y) =
      (∫ y, coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y*
        pekarFieldConvolutionRepresentative y) := by
    apply integral_congr_ae
    filter_upwards [] with y
    exact mul_comm _ _
  rw [←hc] at he
  linarith only [he]

end Spatial.Analysis
