import ExcitationUpperBound.Fiber.Fourier
import ExcitationUpperBound.Fiber.Identity

/-!
# Identification of the upper-bound form with the shared fiber Hamiltonian

The comparison holds at every total momentum, independently of the momentum
bound used later to control the trial states. All transported trial spaces
are normalized using the ambient Fock norm.
-/

set_option autoImplicit false

open Spatial.Bosons Spatial.Coordinates Froehlich.Fiber
open StrongCoupling.Hamiltonian StrongCoupling.MinMax

namespace ExcitationUpperBound

variable {J : Type*} (b : HilbertBasis J ℂ OneBoson)
  (α : ℝ) (hα : 1 ≤ α) (P : Fock.Momentum)

/-- The physical diagonal in the library energy coordinates. -/
theorem fiberHamiltonianForm_diagonal_eq (u : (jointMomentumNumber b).domain)
    (v : EnergySpace P) (hv : Fock.fourier u.val = energyEmbedding P v) :
    SpatialVariational.energy (fiberHamiltonianForm b α hα P) u =
      (momentumForm α P).diagonal v := by
  rw [fiberHamiltonianForm_diagonal_annihilation, momentumForm_diagonal]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_)
    (interaction_eq_at_momentum b P u v hv α hα)
  · refine Finset.sum_congr rfl ?_
    intro j _
    have hk : ‖jointMomentumNumber b u (.inl j) - (P j : ℂ) • u.val‖ = ‖kinetic P j v‖ :=
      (Fock.fourier.norm_map _).symm.trans
        (congrArg norm (fourier_shifted_momentum b P u v hv j))
    exact congrArg (fun r : ℝ => r ^ 2) hk
  · have hn : ‖jointMomentumNumber b u (.inr ())‖ = ‖numberAction P v‖ :=
      (Fock.fourier.norm_map _).symm.trans (congrArg norm (fourier_number_half b P u v hv))
    exact congrArg (fun r : ℝ => α⁻¹ ^ 2 * r ^ 2) hn

/-- The Fourier isometry preserves diagonal values on the original domain. -/
theorem fiberHamiltonianForm_diagonal_fourier (u : (jointMomentumNumber b).domain) :
    SpatialVariational.energy (fiberHamiltonianForm b α hα P) u =
      (momentumDomainForm α P).diagonal (domainFourierAt b P u) := by
  let e := LinearEquiv.ofInjective (energyEmbedding P).toLinearMap (energyEmbedding_injective P)
  apply fiberHamiltonianForm_diagonal_eq b α hα P u (e.symm (domainFourierAt b P u))
  exact (congrArg Subtype.val (e.apply_symm_apply (domainFourierAt b P u))).symm

/-- Polarization identifies the full forms, including off-diagonal matrix elements. -/
theorem fiberHamiltonianForm_eq_pullback :
    fiberHamiltonianForm b α hα P =
      (momentumDomainForm α P).pullback (domainFourierAt b P).toLinearMap := by
  exact MathPhys.Form.eq_of_diagonal _ _ (fiberHamiltonianForm_hermitian b α hα P)
    (((momentumForm_hermitian α P).pullback _).pullback _)
    (fiberHamiltonianForm_diagonal_fourier b α hα P)

/-- The min–max levels are independent of the auxiliary one-particle basis.
The index on each side is the complex dimension of the trial space. -/
theorem minmaxValue_eq_fiberLevel (n : ℕ) :
    SpatialVariational.minmaxValue (fiberHamiltonianForm b α hα P) n =
      fiberLevel α (zero_lt_one.trans_le hα) P n := by
  rw [fiberLevel_eq_momentumDomainForm]
  exact (value_eq_of_linearIsometryEquiv (fiberHamiltonianForm b α hα P)
    (momentumDomainForm α P) (domainFourierAt b P)
    (fun u => (fiberHamiltonianForm_diagonal_fourier b α hα P u).symm) n).symm

end ExcitationUpperBound
