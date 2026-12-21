import ExcitationUpperBound.Pekar.SmoothDensityDecay
import ExcitationUpperBound.Analysis.Translation.SpatialAxisOperatorNorm
noncomputable section
open scoped BigOperators
namespace Spatial.Analysis

theorem pekarSmoothDensity_word_fderiv_bound (a : ℝ)
    (hall : ∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖coordinateWordDerivative w pekarSmoothDensity x‖ ≤ B*Real.exp (-a*‖x‖))
    (w : List (Fin 3)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖fderiv ℝ (coordinateWordDerivative w pekarSmoothDensity) x‖ ≤ C*Real.exp (-a*‖x‖) := by
  classical
  have hex : ∀ j : Fin 3, ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖coordinateWordDerivative (j::w) pekarSmoothDensity x‖ ≤ B*Real.exp (-a*‖x‖) := fun j => hall (j::w)
  choose B hB hbound using hex
  refine ⟨∑ j : Fin 3, B j,Finset.sum_nonneg (fun j _ => hB j),?_⟩
  intro x
  calc
    _ ≤ ∑ j : Fin 3, ‖fderiv ℝ (coordinateWordDerivative w pekarSmoothDensity) x (momentumAxis j)‖ :=
      spatialAxis_clm_norm_le_sum _
    _ = ∑ j : Fin 3, ‖coordinateWordDerivative (j::w) pekarSmoothDensity x‖ := rfl
    _ ≤ ∑ j : Fin 3, B j*Real.exp (-a*‖x‖) := Finset.sum_le_sum (fun j _ => hbound j x)
    _ = _ := (Finset.sum_mul _ _ _).symm

end Spatial.Analysis
