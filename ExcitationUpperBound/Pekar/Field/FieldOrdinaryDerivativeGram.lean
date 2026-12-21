import ExcitationUpperBound.Pekar.Field.FieldOrdinaryWeakIdentification
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem pekarFieldOrdinaryDerivative_gram (j k : Fin 3) :
    ⟪pekarFieldOrdinaryWordL2 [j],pekarFieldOrdinaryWordL2 [k]⟫_ℝ =
      if j=k then pekarFieldTranslationGramConstant else 0 := by
  rw [pekarFieldOrdinaryDerivative_eq_negative_generator,
    pekarFieldOrdinaryDerivative_eq_negative_generator,inner_neg_left,inner_neg_right,neg_neg]
  exact pekarChosenFieldRealSpatialGenerator_gram j k

theorem pekarFieldOrdinaryDerivative_first_norm_sq :
    ‖pekarFieldOrdinaryWordL2 [0]‖^2=pekarFieldTranslationGramConstant := by
  rw [←real_inner_self_eq_norm_sq,pekarFieldOrdinaryDerivative_gram,if_pos rfl]

theorem pekarFieldOrdinaryDerivative_first_norm_sq_pos : 0 < ‖pekarFieldOrdinaryWordL2 [0]‖^2 := by
  rw [pekarFieldOrdinaryDerivative_first_norm_sq]
  exact pekarFieldTranslationGramConstant_pos

end Spatial.Analysis
