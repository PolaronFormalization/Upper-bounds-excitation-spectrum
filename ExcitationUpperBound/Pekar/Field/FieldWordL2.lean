import ExcitationUpperBound.Pekar.Field.FieldWordDecay
import ExcitationUpperBound.Analysis.GradedTailL2
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem memLp_pekarFieldConvolutionRepresentative_word (w : List (Fin 3)) :
    MemLp (coordinateWordDerivative w pekarFieldConvolutionRepresentative) 2 volume := by
  obtain ⟨C,hC,hb⟩ := pekarFieldConvolutionRepresentative_word_decay w
  exact memLp_two_of_graded_tail _
    (coordinateWordDerivative_contDiff_infty _ pekarFieldConvolutionRepresentative_contDiff w).continuous.aestronglyMeasurable
    (2+w.length) (by omega) C hC hb

end Spatial.Analysis
