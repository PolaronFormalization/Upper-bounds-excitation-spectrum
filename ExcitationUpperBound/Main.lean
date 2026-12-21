import ExcitationUpperBound.ComplexHessian
import Mathlib.Data.Finsupp.Encodable
import ExcitationUpperBound.EffectiveMass
import ExcitationUpperBound.Variational.SpatialUpperBound
import ExcitationUpperBound.Fiber.Comparison
import ExcitationUpperBound.Analysis.RationalBoxComplexBasis
import ExcitationUpperBound.Bogoliubov.OccupationLevels

/-!
# Upper bounds for the excitation spectrum

The estimate below is the parabolic bound (2.27) of arXiv:2211.03606
on the momentum ball of radius √(2M) α. In this statement n is the trial
dimension and the paper's occupation index is n − 1. The error constant
and the threshold can depend on n and ε, and are uniform in momentum.
-/

set_option autoImplicit false

open StrongCoupling.Hamiltonian StrongCoupling.MinMax

namespace ExcitationUpperBound

/-- The parabolic upper bound on the physical momentum ball. -/
theorem excitation_upper_bound :
    ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ (α : ℝ) (hα : 0 < α), A ≤ α →
        ∀ P : Fock.Momentum, ‖P‖ ≤ Real.sqrt (2 * StrongCoupling.Pekar.landauPekarMass) * α →
          fiberLevel α hα P n ≤
            StrongCoupling.Pekar.massEnergy 1 + α ^ (-2 : ℝ) *
              (StrongCoupling.Pekar.bogoliubovCorrection +
                StrongCoupling.Bogoliubov.occupationLevel (n - 1)) +
              ‖P‖ ^ 2 / (2 * α ^ 4 * StrongCoupling.Pekar.landauPekarMass) +
              C * α ^ ((-5 / 2 : ℝ) + ε) := by
  intro n hn ε hε
  let b := Spatial.Analysis.rationalComplexHilbertBasis
  let bF := Spatial.Bosons.occupationFockHilbertBasis b
  obtain ⟨C, hC, A, hA, hbound⟩ :=
    Spatial.spatial_minMax_upper_bound b bF (n - 1) hε
  refine ⟨C + 1, A, by linarith, hA, ?_⟩
  intro α hα hlarge P hP
  have ha := hA.trans hlarge
  rw [← landauPekarMass_eq] at hP ⊢
  have h := hbound α ha hlarge P hP
  rw [minmaxValue_eq_fiberLevel, Nat.sub_add_cancel hn, Spatial.parabolicEnergy,
    massEnergy_eq, bogoliubovCorrection_eq, occupationLevel_eq] at h
  exact h.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1)
      (Real.rpow_nonneg hα.le _)) _)

/-- The zero-momentum upper bound, using exactly the spectral quantities
of the strong-coupling lower bound. -/
theorem excitation_upper_bound_zero :
    ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ (α : ℝ) (hα : 0 < α), A ≤ α →
        fiberLevel α hα 0 n ≤
          StrongCoupling.Pekar.massEnergy 1 + α ^ (-2 : ℝ) *
            (StrongCoupling.Pekar.bogoliubovCorrection +
              StrongCoupling.Bogoliubov.occupationLevel (n - 1)) +
            C * α ^ ((-5 / 2 : ℝ) + ε) := by
  intro n hn ε hε
  obtain ⟨C, A, hC, hA, hbound⟩ := excitation_upper_bound n hn ε hε
  refine ⟨C, A, hC, hA, ?_⟩
  intro α hα hlarge
  have hP : ‖(0 : Fock.Momentum)‖ ≤ Real.sqrt (2 * StrongCoupling.Pekar.landauPekarMass) * α := by
    rw [norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hα.le
  simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero]
    using hbound α hα hlarge 0 hP

end ExcitationUpperBound
