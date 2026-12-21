import ExcitationUpperBound.Fiber.HamiltonianForm
import ExcitationUpperBound.Fiber.Domain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact momentum and number-coordinate identities for the physical fiber form. -/

noncomputable section
open scoped InnerProductSpace

namespace Spatial.Bosons

open Spatial.Analysis Spatial.Operators
variable {J : Type*}

theorem physicalFiberGraph_momentum_action (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (u : (jointMomentumNumber b).domain) (j : Fin 3) :
    graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)
      (fiberPhysicalGraphLift b α hα u) (.inl j) =
      phononMomentum b j (originalFiberMomentumInput b u j) := by
  have h := alphaFiberMomentumInput_action b α (fiberPhysicalGraphLift b α hα u) j
  have hinput : alphaFiberMomentumInput b α (fiberPhysicalGraphLift b α hα u) j =
      originalFiberMomentumInput b u j := Subtype.ext (fiberPhysicalGraphLift_ambient b α hα u)
  rw [hinput] at h
  exact h.symm

theorem physicalFiberGraph_number_action (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (u : (jointMomentumNumber b).domain) (i : Unit) :
    graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)
      (fiberPhysicalGraphLift b α hα u) (.inr i) =
      ((α⁻¹ : ℝ) : ℂ) • Spatial.Bosons.phononNumberPower (1 / 2) (originalFiberNumberInput b u) := by
  cases i
  let U := fiberPhysicalGraphLift b α hα u
  have h := congrArg (fun v => graphAction (alphaJointMomentumNumber b α)
    (alphaJointMomentumNumber_closed b α) v (.inr ()))
    ((graphDomainEquiv (alphaJointMomentumNumber b α)
      (alphaJointMomentumNumber_closed b α)).apply_symm_apply U)
  change alphaJointMomentumNumber b α (alphaFiberInput b α U) (.inr ()) = _ at h
  rw [← h, alphaJointMomentumNumber_apply]
  let v : (alphaNumberHalf α).domain :=
    ⟨(alphaFiberInput b α U).val,
      (Submodule.mem_iInf _).mp (alphaFiberInput b α U).property (.inr ())⟩
  change alphaNumberHalf α v = _
  rw [alphaNumberHalf_action α (by linarith)]
  congr 2
  apply Subtype.ext
  exact (alphaFiberInput_val b α U).trans (fiberPhysicalGraphLift_ambient b α hα u)

theorem shiftedFiberFreeAction_momentum (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (u : (jointMomentumNumber b).domain) (j : Fin 3) :
    shiftedFiberFreeAction b α P (fiberPhysicalGraphLift b α hα u) (.inl j) =
      phononMomentum b j (originalFiberMomentumInput b u j) - (P j : ℂ) • u.val := by
  simp only [shiftedFiberFreeAction, sub_apply,
    ContinuousLinearMap.comp_apply, PiLp.sub_apply,
    momentumDisplacement_apply, momentumDisplacementLinear_momentum,
    physicalFiberGraph_momentum_action, fiberPhysicalGraphLift_ambient]

theorem shiftedFiberFreeAction_number (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (u : (jointMomentumNumber b).domain) (i : Unit) :
    shiftedFiberFreeAction b α P (fiberPhysicalGraphLift b α hα u) (.inr i) =
      ((α⁻¹ : ℝ) : ℂ) • Spatial.Bosons.phononNumberPower (1 / 2) (originalFiberNumberInput b u) := by
  simp only [shiftedFiberFreeAction, sub_apply,
    ContinuousLinearMap.comp_apply, PiLp.sub_apply,
    momentumDisplacement_apply, momentumDisplacementLinear_number,
    physicalFiberGraph_number_action, sub_zero]

theorem shiftedFiberFreeAction_physical_norm_sq (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (u : (jointMomentumNumber b).domain) :
    ‖shiftedFiberFreeAction b α P (fiberPhysicalGraphLift b α hα u)‖ ^ 2 =
      (∑ j : Fin 3,
        ‖phononMomentum b j (originalFiberMomentumInput b u j) - (P j : ℂ) • u.val‖ ^ 2) +
      α⁻¹ ^ 2 * ‖Spatial.Bosons.phononNumberPower (1 / 2) (originalFiberNumberInput b u)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  simp only [shiftedFiberFreeAction_momentum, shiftedFiberFreeAction_number,
    Fintype.sum_unique, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The exact momentum-shift identity, with conjugate linearity in the first
argument. No momentum-dependent interaction or domain change is introduced. -/
theorem fiberHamiltonianForm_shift_identity (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (u v : (jointMomentumNumber b).domain) :
    fiberHamiltonianForm b α hα P u v = zeroMomentumPhysicalForm b α hα u v -
      (∑ j : Fin 3, (P j : ℂ) *
        (⟪phononMomentum b j (originalFiberMomentumInput b u j), v.val⟫_ℂ +
         ⟪u.val, phononMomentum b j (originalFiberMomentumInput b v j)⟫_ℂ)) +
      (‖P‖ ^ 2 : ℝ) * ⟪u.val, v.val⟫_ℂ := by
  rw [fiberHamiltonianForm_apply, fiberHamiltonianGraphForm_apply,
    zeroMomentumPhysicalForm_apply, weightedFiberHamiltonianForm_apply]
  simp only [shiftedFiberFreeAction, sub_apply,
    ContinuousLinearMap.comp_apply, inner_sub_left, inner_sub_right]
  rw [momentumDisplacement_inner]
  simp only [
    inner_momentumDisplacement_left, inner_momentumDisplacement_right,
    fiberPhysicalGraphLift_ambient, physicalFiberGraph_momentum_action]
  simp_rw [mul_add, Finset.sum_add_distrib]
  change _ + fiberInteractionGraphForm b α hα _ _ =
    (_ + fiberInteractionGraphForm b α hα _ _) - _ + _
  ring

/-- The actual physical diagonal, including the scaled number term and the
singular interaction inherited from the accepted physical Hamiltonian. -/
theorem fiberHamiltonianForm_diagonal_physical (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (u : (jointMomentumNumber b).domain) :
    SpatialVariational.energy (fiberHamiltonianForm b α hα P) u =
      (∑ j : Fin 3,
        ‖phononMomentum b j (originalFiberMomentumInput b u j) - (P j : ℂ) • u.val‖ ^ 2) +
      α⁻¹ ^ 2 * ‖Spatial.Bosons.phononNumberPower (1 / 2) (originalFiberNumberInput b u)‖ ^ 2 +
      (fiberInteractionGraphForm b α hα
        (fiberPhysicalGraphLift b α hα u) (fiberPhysicalGraphLift b α hα u)).re := by
  change (fiberHamiltonianGraphForm b α hα P
    (fiberPhysicalGraphLift b α hα u) (fiberPhysicalGraphLift b α hα u)).re = _
  rw [fiberHamiltonianGraphForm_diagonal, shiftedFiberFreeAction_physical_norm_sq]

/-- The field contribution has the negative physical coupling. The source
annihilation form already includes the factor `α⁻¹`. -/
theorem fiberInteractionGraphForm_diagonal_annihilation (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (u : AlphaMomentumNumberGraph b α) :
    (fiberInteractionGraphForm b α hα u u).re =
      -2 * (weightedFiberSingularAnnihilationForm unitConfigurationWeight
        unitConfigurationWeight_measurable (r := 1) (by norm_num)
        unitConfigurationWeight_bound unitConfigurationWeight_permutation b
        unitConfigurationWeight_covariance α hα (dilationAmplitude (2 * Real.pi)) u u).re := by
  have h := weightedFiberHamiltonianForm_negative_coupling unitConfigurationWeight
    unitConfigurationWeight_measurable (r := 1) (by norm_num)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation b
    unitConfigurationWeight_covariance α hα (dilationAmplitude (2 * Real.pi)) u
  have hinner : (⟪graphAction (alphaJointMomentumNumber b α)
      (alphaJointMomentumNumber_closed b α) u,
      graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u⟫_ℂ).re =
      ‖graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ)
      (graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u)).symm
  rw [weightedFiberHamiltonianForm_apply, Complex.add_re, hinner] at h
  change _ + (fiberInteractionGraphForm b α hα u u).re = _ at h
  linarith

theorem fiberHamiltonianForm_diagonal_annihilation (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (u : (jointMomentumNumber b).domain) :
    SpatialVariational.energy (fiberHamiltonianForm b α hα P) u =
      (∑ j : Fin 3,
        ‖phononMomentum b j (originalFiberMomentumInput b u j) - (P j : ℂ) • u.val‖ ^ 2) +
      α⁻¹ ^ 2 * ‖Spatial.Bosons.phononNumberPower (1 / 2) (originalFiberNumberInput b u)‖ ^ 2 -
      2 * (weightedFiberSingularAnnihilationForm unitConfigurationWeight
        unitConfigurationWeight_measurable (r := 1) (by norm_num)
        unitConfigurationWeight_bound unitConfigurationWeight_permutation b
        unitConfigurationWeight_covariance α hα (dilationAmplitude (2 * Real.pi))
          (fiberPhysicalGraphLift b α hα u) (fiberPhysicalGraphLift b α hα u)).re := by
  rw [fiberHamiltonianForm_diagonal_physical, fiberInteractionGraphForm_diagonal_annihilation]
  ring

end Spatial.Bosons
