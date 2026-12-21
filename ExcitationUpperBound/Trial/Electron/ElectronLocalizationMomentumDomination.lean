import ExcitationUpperBound.Trial.Electron.ElectronLocalizationKineticIMS
import StrongCoupling.Spatial.Fock.MomentumCommutators
import StrongCoupling.Spatial.Fock.SmoothProductCore

/-! The coordinate momentum is dominated by the actual radial momentum on
original electron–phonon space. -/
noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- The original coordinate momentum is defined on every finite-energy form
vector and bounded by its radial momentum action. -/
theorem electronLocalization_form_momentum_domination (j : Fin 3)
    (u : Spatial.Bosons.FreeFormDomain) :
    ∃ hj : (u.val : Spatial.Bosons.ElectronPhononSpace) ∈
      (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).domain,
      ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j ⟨(u.val : Spatial.Bosons.ElectronPhononSpace), hj⟩‖ ≤
        ‖freeMomentumModulus
          ⟨(u.val : Spatial.Bosons.ElectronPhononSpace), freeForm_momentum_mem
            (show freeFormOperator.domain from u)⟩‖ := by
  let v : freeFormOperator.domain := u
  obtain ⟨hj, hbound⟩ := physicalSectorMultiplier_domination
    (fun (_ : ℕ) (q : Spatial.EuclideanSpace3) => q j)
    (fun (_ : ℕ) (q : Spatial.EuclideanSpace3) => ‖q‖)
    (fun _ => electronCoordinate_measurable j) (C := 1) (by norm_num)
    (fun _ q => by simpa only [one_mul, abs_norm] using electronCoordinate_abs_le q j)
    ⟨(u.val : Spatial.Bosons.ElectronPhononSpace), freeForm_momentum_mem v⟩
  have hbound' :
      ‖electronMomentumCoordinate j ⟨u.val, hj⟩‖ ≤
        ‖freeMomentumModulus ⟨u.val, freeForm_momentum_mem
          (show freeFormOperator.domain from u)⟩‖ := by
    simpa only [electronMomentumCoordinate, freeMomentumModulus, v, one_mul] using hbound
  have hg : (u.val, electronMomentumCoordinate j ⟨u.val, hj⟩) ∈
      (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph :=
    (commutatorMomentum_graph j _ _).mp ((electronMomentumCoordinate j).mem_graph ⟨u.val, hj⟩)
  have hm := (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_domain_of_mem_graph hg
  refine ⟨hm, ?_⟩
  have heq := (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph_snd_inj
    ((momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph ⟨u.val, hm⟩) hg rfl
  calc
    ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j ⟨u.val, hm⟩‖ =
        ‖electronMomentumCoordinate j ⟨u.val, hj⟩‖ := congrArg norm heq
    _ ≤ _ := hbound' 

end Spatial.Analysis
