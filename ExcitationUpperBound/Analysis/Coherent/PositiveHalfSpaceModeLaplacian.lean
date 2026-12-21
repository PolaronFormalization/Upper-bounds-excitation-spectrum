import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeRegularity
import ExcitationUpperBound.Analysis.Coherent.ClassicalRealLaplacian

/-! The precise third-derivative commutation used when differentiating the
unit-Q equation. Smoothness of Q is already proved. -/
noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

lemma pekarUnitChoquard_laplacian_directional_comm (j : Fin 3)
    (x : Spatial.EuclideanSpace3) :
    fderiv ℝ (spatialClassicalLaplacian pekarUnitChoquardRepresentative) x (momentumAxis j) =
      spatialClassicalLaplacian (fun y =>
        fderiv ℝ pekarUnitChoquardRepresentative y (momentumAxis j)) x := by
  have hdiff (k : Fin 3) : DifferentiableAt ℝ
      (fun y => fderiv ℝ (fun z => fderiv ℝ pekarUnitChoquardRepresentative z
        (momentumAxis k)) y (momentumAxis k)) x :=
    ((pekarUnitChoquard_word_contDiff [k, k]).differentiable (by simp)) x
  unfold spatialClassicalLaplacian
  rw [fderiv_fun_sum (fun k _ => hdiff k)]
  simp only [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  have hp : ([j, k, k] : List (Fin 3)).Perm [k, k, j] := by
    exact (List.perm_append_comm : ([j] ++ [k, k] : List (Fin 3)).Perm ([k, k] ++ [j]))
  have he := coordinateWordDerivative_perm hp
    (pekarUnitChoquardRepresentative_contDiff.of_le (show (3 : WithTop ℕ∞) ≤ ∞ by simp))
    (by simp : ([j, k, k] : List (Fin 3)).length ≤ 3)
  exact congrFun he x

end Spatial.Analysis
