import ExcitationUpperBound.Fiber.PhysicalFormKineticCoercivity
import ExcitationUpperBound.Fock.ConstantWeylKineticControl
noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- Uniform constant fixed before coupling, state, and Weyl displacement. -/
def physicalEnergyWindowKineticConstant (e D : ℝ) : ℝ :=
  Real.sqrt (2 * (|e| + |D| + fullPhysicalKineticRemainder)) + 1

theorem physicalEnergyWindowKineticConstant_pos (e D : ℝ) :
    0 < physicalEnergyWindowKineticConstant e D := by
  unfold physicalEnergyWindowKineticConstant
  positivity

/-- Actual electron kinetic control from the original physical energy window. -/
theorem physicalEnergyWindow_kinetic (e D α : ℝ) (ha : 1 ≤ α)
    (u : Spatial.Bosons.FreeFormDomain) (hunit : ‖u.val‖ ^ 2 = 1)
    (henergy : (fullSpacePhysicalForm α ha (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re ≤ e + D * α⁻¹ ^ 2) :
    ‖freeMomentumModulus ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ≤
      physicalEnergyWindowKineticConstant e D := by
  have hco := fullSpacePhysicalForm_kinetic_number_coercivity α ha u
  rw [hunit, mul_one] at hco
  have hi : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
  have hi1 : α⁻¹ ≤ 1 := (inv_le_one₀ (by linarith : 0 < α)).mpr ha
  have hisq : α⁻¹ ^ 2 ≤ 1 := by nlinarith
  have hD : D * α⁻¹ ^ 2 ≤ |D| := calc
    D * α⁻¹ ^ 2 ≤ |D| * α⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self D) (sq_nonneg _)
    _ ≤ |D| * 1 := mul_le_mul_of_nonneg_left hisq (abs_nonneg D)
    _ = |D| := mul_one _
  have hN : 0 ≤ α⁻¹ ^ 2 * ‖freeRootNumber
      ⟨u.val, freeForm_rootNumber_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb : 0 ≤ 2 * (|e| + |D| + fullPhysicalKineticRemainder) := by
    have := fullPhysicalKineticRemainder_pos
    positivity
  have hs := Real.sq_sqrt hb
  have hp := Real.sqrt_nonneg (2 * (|e| + |D| + fullPhysicalKineticRemainder))
  unfold physicalEnergyWindowKineticConstant
  nlinarith only [hco, henergy, hD, hN, le_abs_self e, hs, hp,
    norm_nonneg (freeMomentumModulus ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩)]

/-- The same uniform bound after any constant photon Weyl displacement. -/
theorem physicalEnergyWindow_displaced_kinetic (e D α : ℝ) (ha : 1 ≤ α)
    (u : Spatial.Bosons.FreeFormDomain) (hunit : ‖u.val‖ ^ 2 = 1)
    (henergy : (fullSpacePhysicalForm α ha (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re ≤ e + D * α⁻¹ ^ 2) (f : Spatial.Bosons.OneBoson) :
    ‖freeMomentumModulus ⟨(constantWeylFreeInput f u).val,
      freeForm_momentum_mem (constantWeylFreeInput f u)⟩‖ ≤
      physicalEnergyWindowKineticConstant e D := by
  rw [constantWeylFreeInput_momentum_norm]
  exact physicalEnergyWindow_kinetic e D α ha u hunit henergy

end Spatial.Analysis
