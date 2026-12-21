import ExcitationUpperBound.Fiber.Identity

/-! The polarized original fiber form in physical momentum and number coordinates. -/

noncomputable section
set_option autoImplicit false

namespace Spatial.Bosons

open Analysis Operators
open scoped InnerProductSpace

variable {J : Type*}

theorem fiberHamiltonianForm_pairing_physical
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (u v : (jointMomentumNumber b).domain) :
    fiberHamiltonianForm b α hα P u v =
      (∑ j : Fin 3,
        ⟪phononMomentum b j (originalFiberMomentumInput b u j) - (P j : ℂ) • u.val,
          phononMomentum b j (originalFiberMomentumInput b v j) - (P j : ℂ) • v.val⟫_ℂ) +
      ((α⁻¹ ^ 2 : ℝ) : ℂ) *
        ⟪Spatial.Bosons.phononNumberPower (1 / 2) (originalFiberNumberInput b u),
          Spatial.Bosons.phononNumberPower (1 / 2) (originalFiberNumberInput b v)⟫_ℂ +
      fiberInteractionGraphForm b α hα
        (fiberPhysicalGraphLift b α hα u) (fiberPhysicalGraphLift b α hα v) := by
  rw [fiberHamiltonianForm_apply, fiberHamiltonianGraphForm_apply,
    PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [shiftedFiberFreeAction_momentum, shiftedFiberFreeAction_number,
    Fintype.sum_unique, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← pow_two, ← Complex.ofReal_pow]

end Spatial.Bosons
