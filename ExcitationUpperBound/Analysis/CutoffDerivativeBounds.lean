import ExcitationUpperBound.Analysis.CoordinateDerivativeWords
import ExcitationUpperBound.Analysis.ScaledCompactTests
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Exact real-to-complex derivative transport for the fixed spatial cutoffs,
with the uniform derivative powers needed in the Sobolev core argument. -/
noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

lemma coordinateWordDerivative_spatialCutoff (w : List (Fin 3)) (R : ℝ) (hR : 0 < R)
    (x : Spatial.EuclideanSpace3) :
    coordinateWordDerivative w (fun y => (spatialCutoff R y : ℂ)) x =
      (iteratedFDeriv ℝ w.length (spatialCutoff R) x
        (fun i => momentumAxis (w.get i)) : ℂ) := by
  change coordinateWordDerivative w (compactScaledCutoff R hR).val x = _
  rw [← CompactSchwartzTest.coordinateWordDerivative_coe,
    CompactSchwartzTest.coordinateWordDerivative_eq_iterated,
    CompactSchwartzTest.iteratedCoordinateDerivative_apply]
  change iteratedFDeriv ℝ w.length (Complex.ofRealCLM ∘ spatialCutoff R) x
    (fun i => momentumAxis (w.get i)) = _
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left
    ((spatialCutoff_contDiff R).contDiffAt (x := x)) (by simp)]
  rfl

/-- One bound per derivative order works for every coordinate word of that order
and every positive cutoff radius. -/
theorem spatialCutoff_complex_word_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R > 0, ∀ w : List (Fin 3), w.length = n →
      ∀ x : Spatial.EuclideanSpace3,
      ‖coordinateWordDerivative w (fun y => (spatialCutoff R y : ℂ)) x‖ ≤
        C * (R⁻¹) ^ n := by
  obtain ⟨C, hC, hb⟩ := spatialCutoff_coordinate_bound n
  refine ⟨C, hC, ?_⟩
  intro R hR w hw x
  subst n
  rw [coordinateWordDerivative_spatialCutoff w R hR x, Complex.norm_real]
  exact hb R hR x w.get

end Spatial.Analysis
