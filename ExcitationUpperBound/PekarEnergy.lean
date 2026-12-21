import ExcitationUpperBound.Pekar.Functional.Functional
import StrongCoupling.Classical.Functional.Basic

/-!
# Identification of the Pekar energy

The trial-state estimates use the dual Sobolev construction of the optimal
field. The shared strong-coupling theory uses a convolution representative.
Both electron energies have the same Coulomb formula on the same weak
derivative graph. This identifies the constrained infima at every mass.
-/

set_option autoImplicit false

namespace ExcitationUpperBound

open Spatial.Analysis

/-- Both constructions of the Pekar functional have Coulomb coefficient `1 / (4π)`. -/
theorem electronEnergy_eq (u : SobolevWeakSpace 1) :
    pekarElectronEnergy u = StrongCoupling.Pekar.electronEnergy u :=
  (pekarElectronEnergy_eq_coulomb u).trans
    (StrongCoupling.Pekar.electronEnergy_eq_coulomb u).symm

/-- The trial-state bound and the lower bound use the same constrained infimum. -/
theorem massEnergy_eq (m : ℝ) :
    pekarMassEnergy m = StrongCoupling.Pekar.massEnergy m := by
  exact congrArg (fun E : SobolevWeakSpace 1 → ℝ =>
    sInf (E '' {u : SobolevWeakSpace 1 | ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = m}))
    (funext electronEnergy_eq)

end ExcitationUpperBound
