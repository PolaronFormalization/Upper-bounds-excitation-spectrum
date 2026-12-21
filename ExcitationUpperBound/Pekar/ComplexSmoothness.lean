import ExcitationUpperBound.Pekar.ComplexBootstrapStep
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderRestriction
import ExcitationUpperBound.Analysis.Sobolev.SobolevAllOrderRepresentative
import ExcitationUpperBound.Pekar.StrictPositivity

/-! Smoothness of the original complex Pekar electron and its actual Euler
potential. The finite-order iteration uses no phase or reality assumption. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace Spatial.Analysis

/-- Every finite graph order represents the same original complex electron. -/
theorem exists_pekar_complex_minimizer_all_sobolev (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) (m : ℕ) :
    ∃ v : SobolevWeakSpace m,
      v.val (SobolevMultiIndex.zero m) = u.val (SobolevMultiIndex.zero 1) := by
  have heven : ∀ n : ℕ, ∃ v : SobolevWeakSpace (2 * n + 2),
      v.val (SobolevMultiIndex.zero (2 * n + 2)) = u.val (SobolevMultiIndex.zero 1) := by
    intro n
    induction n with
    | zero =>
      simpa only [Nat.mul_zero, Nat.zero_add] using
        exists_pekar_minimizer_sobolev_two u hmass henergy
    | succ n ih =>
      obtain ⟨v, hv⟩ := ih
      have hstep := pekar_complex_minimizer_bootstrap_step (m := 2 * n + 2)
        (by omega) u v hv hmass henergy
      have hidx : 2 * n + 2 + 2 = 2 * (n + 1) + 2 := by omega
      change ∃ v : SobolevWeakSpace (2 * (n + 1) + 2),
        v.val (SobolevMultiIndex.zero (2 * (n + 1) + 2)) = u.val (SobolevMultiIndex.zero 1)
      rw [← hidx]
      exact hstep
  obtain ⟨v, hv⟩ := heven m
  obtain ⟨w, hw⟩ := exists_sobolevWeakSpace_of_order_le
    (n := m) (m := 2 * m + 2) (by omega) v
  exact ⟨w, hw.trans hv⟩

/-- Full classical smoothness of the actual complex minimizer representative,
with all coordinate-word derivatives continuous, bounded and vanishing at
infinity, together with smoothness of its original Coulomb Euler potential. -/
theorem pekar_complex_minimizer_smooth (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    ContDiff ℝ ∞ (pekarMinimizerRepresentative u) ∧
      (∀ w : List (Fin 3),
        Continuous (coordinateWordDerivative w (pekarMinimizerRepresentative u)) ∧
        Tendsto (coordinateWordDerivative w (pekarMinimizerRepresentative u))
          (cocompact Spatial.EuclideanSpace3) (𝓝 0) ∧
        Bornology.IsBounded (range
          (coordinateWordDerivative w (pekarMinimizerRepresentative u)))) ∧
      ContDiff ℝ ∞ (pekarCoulombPotential u) := by
  have hall := exists_pekar_complex_minimizer_all_sobolev u hmass henergy
  have hrep := continuous_representative_smooth_of_all_sobolev_orders
    (u.val (SobolevMultiIndex.zero 1)) hall
    (continuous_pekarMinimizerRepresentative u)
    (pekarMinimizerRepresentative_ae u hmass henergy).symm
  exact ⟨hrep.1, hrep.2, pekar_minimizer_potential_contDiff_infty u hmass henergy⟩

/-- The same potential has bounded derivatives through every finite admitted
order; this is a statement about the original potential, not a replacement. -/
theorem pekar_complex_minimizer_potential_all_derivative_bounds
    (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    ∀ m : ℕ, 2 ≤ m → ∃ C : SobolevMultiIndex m → ℝ, (∀ γ, 0 ≤ C γ) ∧
      ∀ (γ : SobolevMultiIndex m) (x : Spatial.EuclideanSpace3),
        ‖sobolevCoefficientDerivative γ (pekarCoulombPotential u) x‖ ≤ C γ :=
  fun m hm => exists_pekar_complex_minimizer_potential_derivative_bounds u hmass henergy m hm

end Spatial.Analysis
