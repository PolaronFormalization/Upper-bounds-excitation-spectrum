import ExcitationUpperBound.Analysis.RealConfigurationFiberGraphs
import StrongCoupling.Spatial.Energy.PhysicalVariationalInputs
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators
variable {J : Type*}

theorem alphaFiberGraph_norm_sq (B : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 1 ≤ α)
    (u : AlphaMomentumNumberGraph B α) :
    ‖u‖^2=‖alphaFiberAmbient B α u‖^2+
      (∑ j : Fin 3, ‖phononMomentum B j (alphaFiberMomentumInput B α u j)‖^2)+
      α⁻¹^2*‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (alphaFiberNumberInput B α (by linarith) u)‖^2 := by
  have hsq := graphDomain_norm_sq (alphaJointMomentumNumber B α) (alphaJointMomentumNumber_closed B α) u
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type] at hsq
  simp only [Fintype.sum_unique] at hsq
  have hN : graphAction (alphaJointMomentumNumber B α) (alphaJointMomentumNumber_closed B α) u (.inr ())=
      ((α⁻¹:ℝ):ℂ) • Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (alphaFiberNumberInput B α (by linarith) u) := by
    have h := congrArg (fun v => graphAction (alphaJointMomentumNumber B α)
      (alphaJointMomentumNumber_closed B α) v (.inr ()))
      ((graphDomainEquiv (alphaJointMomentumNumber B α) (alphaJointMomentumNumber_closed B α)).apply_symm_apply u)
    change alphaJointMomentumNumber B α (alphaFiberInput B α u) (.inr ())=_ at h
    rw [←h,alphaJointMomentumNumber_apply]
    let v : (alphaNumberHalf α).domain := ⟨(alphaFiberInput B α u).val,
      (Submodule.mem_iInf _).mp (alphaFiberInput B α u).property (.inr ())⟩
    change alphaNumberHalf α v=_
    rw [alphaNumberHalf_action α (by linarith)]
    congr 2
    exact Subtype.ext (alphaFiberInput_val B α u)
  rw [hN,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hsq
  simp_rw [←alphaFiberMomentumInput_action] at hsq
  change ‖u‖^2=‖alphaFiberAmbient B α u‖^2+_ at hsq
  simpa only [add_assoc] using hsq

theorem fiberPhysicalGraphLift_norm_physical (B : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (u : (jointMomentumNumber B).domain) :
    ‖fiberPhysicalGraphLift B α hα u‖^2=‖u.val‖^2+
      (∑ j : Fin 3, ‖phononMomentum B j (originalFiberMomentumInput B u j)‖^2)+
      α⁻¹^2*‖Spatial.Bosons.phononNumberPower (1/2) (originalFiberNumberInput B u)‖^2 := by
  have hA := fiberPhysicalGraphLift_ambient B α hα u
  have hP (j : Fin 3) : alphaFiberMomentumInput B α (fiberPhysicalGraphLift B α hα u) j=
      originalFiberMomentumInput B u j := Subtype.ext hA
  have hN : alphaFiberNumberInput B α (by linarith) (fiberPhysicalGraphLift B α hα u)=
      originalFiberNumberInput B u := Subtype.ext hA
  have h := alphaFiberGraph_norm_sq B α hα (fiberPhysicalGraphLift B α hα u)
  simp_rw [hP] at h
  rw [hA,hN] at h
  exact h

end Spatial.Analysis
