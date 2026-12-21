import ExcitationUpperBound.Pekar.Translations.TranslationScores
noncomputable section
namespace Spatial.Analysis

theorem pekarTranslationScore_density (i : Fin 3) (y : Spatial.EuclideanSpace3) :
    pekarTranslationScore i y*(pekarFieldConvolutionRepresentative y)^2 =
      -(coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y*
        pekarFieldConvolutionRepresentative y)/(2*pekarFieldTranslationGramConstant) := by
  dsimp only [pekarTranslationScore]
  field_simp [ne_of_gt pekarFieldTranslationGramConstant_pos,ne_of_gt (pekarFieldConvolutionRepresentative_pos y)]
  <;> ring

theorem pekarTranslationScore_field_first (i j : Fin 3) (y : Spatial.EuclideanSpace3) :
    pekarTranslationScore i y*pekarFieldConvolutionRepresentative y*
      coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y =
      -(coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y*
        coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y)/(2*pekarFieldTranslationGramConstant) := by
  dsimp only [pekarTranslationScore]
  field_simp [ne_of_gt pekarFieldTranslationGramConstant_pos,ne_of_gt (pekarFieldConvolutionRepresentative_pos y)]
  <;> ring

theorem pekarTranslationScore_sq_density (i : Fin 3) (y : Spatial.EuclideanSpace3) :
    (pekarTranslationScore i y)^2*(pekarFieldConvolutionRepresentative y)^2 =
      (coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y)^2/
        (4*pekarFieldTranslationGramConstant^2) := by
  dsimp only [pekarTranslationScore]
  field_simp [ne_of_gt pekarFieldTranslationGramConstant_pos,ne_of_gt (pekarFieldConvolutionRepresentative_pos y)]
  <;> ring

end Spatial.Analysis
