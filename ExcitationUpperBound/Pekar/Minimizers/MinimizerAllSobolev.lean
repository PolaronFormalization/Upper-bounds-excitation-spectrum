import ExcitationUpperBound.Pekar.BootstrapStep
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderRestriction

/-! All finite Sobolev orders of an actual real Pekar minimizer, obtained
by the proved finite-order multiplier and elliptic gain. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- Iterating the actual elliptic bootstrap preserves the original zeroth
L² class at each even order. No smoothness hypothesis is assumed. -/
theorem exists_pekar_minimizer_sobolev_even (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (hu : ∀ᵐ x ∂volume, (u.val (SobolevMultiIndex.zero 1) x).im = 0) :
    ∀ n : ℕ, ∃ v : SobolevWeakSpace (2 * n + 2),
      v.val (SobolevMultiIndex.zero (2 * n + 2)) = u.val (SobolevMultiIndex.zero 1) := by
  intro n
  induction n with
  | zero =>
    simpa only [Nat.mul_zero, Nat.zero_add] using
      exists_pekar_minimizer_sobolev_two u hmass henergy
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih
    have hstep := pekar_minimizer_bootstrap_step (m := 2 * n + 2)
      (by omega) u v hv hu hmass henergy
    have hidx : 2 * n + 2 + 2 = 2 * (n + 1) + 2 := by omega
    change ∃ v : SobolevWeakSpace (2 * (n + 1) + 2),
      v.val (SobolevMultiIndex.zero (2 * (n + 1) + 2)) = u.val (SobolevMultiIndex.zero 1)
    rw [← hidx]
    exact hstep

/-- Every finite order is represented in the original weak graph by the
same electron class as the given normalized real minimizer. -/
theorem exists_pekar_minimizer_all_sobolev (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (hu : ∀ᵐ x ∂volume, (u.val (SobolevMultiIndex.zero 1) x).im = 0)
    (m : ℕ) :
    ∃ v : SobolevWeakSpace m,
      v.val (SobolevMultiIndex.zero m) = u.val (SobolevMultiIndex.zero 1) := by
  obtain ⟨v, hv⟩ := exists_pekar_minimizer_sobolev_even u hmass henergy hu m
  obtain ⟨w, hw⟩ := exists_sobolevWeakSpace_of_order_le
    (n := m) (m := 2 * m + 2) (by omega) v
  exact ⟨w, hw.trans hv⟩

end Spatial.Analysis
