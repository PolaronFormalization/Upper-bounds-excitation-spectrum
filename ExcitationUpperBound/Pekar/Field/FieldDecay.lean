import ExcitationUpperBound.Pekar.Field.FieldOrdinaryDerivativeGram
import ExcitationUpperBound.Pekar.Field.FieldPositiveLowerBound
import ExcitationUpperBound.Pekar.Field.FieldConvolutionGeometry
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis

/-- Full field-decay contract for the smooth representative of the ORIGINAL
chosen L² field. Every derivative is ordinary; derivative L² classes are the
actual classes of those functions, identified with the original weak derivatives. -/
theorem pekarFieldDecay :
    (pekarChosenField =ᵐ[volume] (fun y => (pekarFieldConvolutionRepresentative y:ℂ))) ∧
    ContDiff ℝ ∞ pekarFieldConvolutionRepresentative ∧
    (∀ y, 0 < pekarFieldConvolutionRepresentative y) ∧
    (∀ x y : Spatial.EuclideanSpace3, ‖x‖=‖y‖ →
      pekarFieldConvolutionRepresentative x=pekarFieldConvolutionRepresentative y) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ y, c/(1+‖y‖)^2 ≤ pekarFieldConvolutionRepresentative y) ∧
    (∀ w : List (Fin 3), ∃ C : ℝ, 0 ≤ C ∧ ∀ y,
      |coordinateWordDerivative w pekarFieldConvolutionRepresentative y| ≤ C/(1+‖y‖)^(2+w.length)) ∧
    (∀ w : List (Fin 3), MemLp (coordinateWordDerivative w pekarFieldConvolutionRepresentative) 2 volume) ∧
    0 < ‖pekarFieldOrdinaryWordL2 [0]‖^2 ∧
    (∀ j k : Fin 3, ⟪pekarFieldOrdinaryWordL2 [j],pekarFieldOrdinaryWordL2 [k]⟫_ℝ =
      if j=k then ‖pekarFieldOrdinaryWordL2 [0]‖^2 else 0) := by
  refine ⟨pekarChosenField_ae_convolution,pekarFieldConvolutionRepresentative_contDiff,
    pekarFieldConvolutionRepresentative_pos,pekarFieldConvolutionRepresentative_radial,
    pekarFieldConvolutionRepresentative_positive_lower,pekarFieldConvolutionRepresentative_word_decay,
    memLp_pekarFieldConvolutionRepresentative_word,pekarFieldOrdinaryDerivative_first_norm_sq_pos,?_⟩
  intro j k
  rw [pekarFieldOrdinaryDerivative_first_norm_sq]
  exact pekarFieldOrdinaryDerivative_gram j k

end Spatial.Analysis
