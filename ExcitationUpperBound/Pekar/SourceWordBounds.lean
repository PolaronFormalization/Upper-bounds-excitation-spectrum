import ExcitationUpperBound.Pekar.FirstDerivativeExponentialDecay
import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordProductDecay

/-! Actual bounded coordinate words of the original potential, electron and
smooth Yukawa source. These justify further source differentiations. -/
noncomputable section
open Set
open scoped ContDiff
namespace Spatial.Analysis

lemma exists_pekarPotential_word_bound (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) (w : List (Fin 3)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖coordinateWordDerivative w (pekarCoulombPotential u) x‖ ≤ B := by
  let m := w.length + 2
  let β : SobolevMultiIndex m := ⟨fun j => w.count j, by
    rw [Fin.sum_univ_three]
    have hc := coordinateWord_count_sum w
    dsimp [m]
    omega⟩
  obtain ⟨C, hC, hc⟩ := exists_pekar_complex_minimizer_potential_derivative_bounds
    u hmass henergy m (by dsimp [m]; omega)
  have he : coordinateWordDerivative w (pekarCoulombPotential u) =
      sobolevCoefficientDerivative β (pekarCoulombPotential u) := by
    rw [coordinateWordDerivative_eq_block (pekar_minimizer_potential_contDiff_infty u hmass henergy) w]
    rfl
  refine ⟨C β, hC β, ?_⟩
  intro x
  rw [he]
  exact hc β x

lemma exists_pekarRepresentative_word_bound (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) (w : List (Fin 3)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖coordinateWordDerivative w (pekarMinimizerRepresentative u) x‖ ≤ B := by
  have hb := ((pekar_complex_minimizer_smooth u hmass henergy).2.1 w).2.2
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x
  exact (hC _ ⟨x, rfl⟩).trans (le_max_left _ _)

/-- Every derivative used in the source-convolution commutation has a
proved global bound, obtained from the finite Leibniz formula. -/
theorem exists_pekar_smoothSource_word_bound (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) (w : List (Fin 3)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖coordinateWordDerivative w (fun y =>
        pekarCoulombPotential u y * pekarMinimizerRepresentative u y) x‖ ≤ B := by
  have hgb : ∀ z : List (Fin 3), z.length ≤ w.length → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x, ‖coordinateWordDerivative z (pekarMinimizerRepresentative u) x‖ ≤
        B * Real.exp (-(0 : ℝ) * ‖x‖) := by
    intro z _
    obtain ⟨B, hB, hb⟩ := exists_pekarRepresentative_word_bound u hmass henergy z
    exact ⟨B, hB, fun x => by simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using hb x⟩
  obtain ⟨B, hB, hb⟩ := exists_coordinateWord_product_exponential_bound
    (pekarCoulombPotential u) (pekarMinimizerRepresentative u)
    (pekar_minimizer_potential_contDiff_infty u hmass henergy)
    (pekar_complex_minimizer_smooth u hmass henergy).1
    (exists_pekarPotential_word_bound u hmass henergy) 0 w.length hgb w le_rfl
  exact ⟨B, hB, fun x => by simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using hb x⟩

end Spatial.Analysis
