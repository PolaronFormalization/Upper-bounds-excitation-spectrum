import StrongCoupling.Spatial.Fourier.MomentumNumberCore

/-!
# Components of a vector in the common fiber domain

These maps retain the ambient vector and project its domain certificate
onto a momentum coordinate or the square-root number domain.
-/

noncomputable section

open Spatial.Bosons

namespace Spatial.Analysis

variable {J : Type*} (b : HilbertBasis J ℂ OneBoson) (u : (jointMomentumNumber b).domain)

/-- The same vector as input to the j-th phonon momentum operator. -/
def originalFiberMomentumInput (j : Fin 3) : (phononMomentum b j).domain :=
  ⟨u.val, (Submodule.mem_iInf _).mp ((jointMomentumNumber_domain b u.val).mp u.property).1 j⟩

/-- The same vector as input to the square root of the number operator. -/
def originalFiberNumberInput : (phononNumberPower (1 / 2)).domain :=
  ⟨u.val, ((jointMomentumNumber_domain b u.val).mp u.property).2⟩

end Spatial.Analysis
