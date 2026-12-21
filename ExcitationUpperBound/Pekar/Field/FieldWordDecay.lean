import ExcitationUpperBound.Pekar.Field.FieldWordLargeRadius
import ExcitationUpperBound.Analysis.GradedTailClosure
noncomputable section
namespace Spatial.Analysis

theorem pekarFieldConvolutionRepresentative_word_decay (w : List (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Spatial.EuclideanSpace3,
      |coordinateWordDerivative w pekarFieldConvolutionRepresentative y| ≤
        C/(1+‖y‖)^(2+w.length) := by
  obtain ⟨a,ha,hall⟩ := pekarField_word_large_radius
  obtain ⟨P,Q,hP,hQ,hlarge⟩ := hall w
  obtain ⟨G,hG,hglobal⟩ := pekarFieldConvolutionRepresentative_word_bounded w
  exact graded_tail_of_global_and_large_bound
    (coordinateWordDerivative w pekarFieldConvolutionRepresentative) (2+w.length)
    G P Q a hG hP hQ ha hglobal hlarge

end Spatial.Analysis
