import ExcitationUpperBound.Pekar.Field.FieldDecay
import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordQuotient
noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

/-- The literal source score, with the original derivative Gram constant. -/
def pekarTranslationScore (j : Fin 3) (y : Spatial.EuclideanSpace3) : ℝ :=
  -coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y /
    (2*pekarFieldTranslationGramConstant*pekarFieldConvolutionRepresentative y)

theorem pekarTranslationScore_contDiff (j : Fin 3) : ContDiff ℝ ∞ (pekarTranslationScore j) := by
  apply (coordinateWordDerivative_contDiff_infty _ pekarFieldConvolutionRepresentative_contDiff [j]).neg.div
    (contDiff_const.mul pekarFieldConvolutionRepresentative_contDiff)
  intro y
  exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt pekarFieldTranslationGramConstant_pos))
    (ne_of_gt (pekarFieldConvolutionRepresentative_pos y))

end Spatial.Analysis
