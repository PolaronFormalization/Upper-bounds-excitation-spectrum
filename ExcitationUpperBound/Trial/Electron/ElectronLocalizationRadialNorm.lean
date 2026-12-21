import ExcitationUpperBound.Trial.Electron.ElectronLocalizationNumberTransport

/-! The exact original radial electron momentum norm is the sum of the three
coordinate momentum graph-output norms. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Coordinate graph outputs determine the actual physical radial momentum
norm, with no cutoff or interaction assumption. -/
theorem freeMomentumModulus_norm_sq_of_coordinate_graph
    (v : Spatial.Bosons.ElectronPhononSpace) (hr : v ∈ freeMomentumModulus.domain)
    (d : Fin 3 → Spatial.Bosons.ElectronPhononSpace)
    (hg : ∀ j : Fin 3, (v, (-Complex.I) • d j) ∈
      (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph) :
    ‖freeMomentumModulus ⟨v, hr⟩‖ ^ 2 =
      ∑ j : Fin 3, ‖d j‖ ^ 2 := by
  have hr' : v ∈ (absoluteMomentumPower (H := Spatial.Bosons.BosonicFockSpace) 1).domain := by
    simpa only [← freeMomentumModulus_eq_absoluteMomentumPower] using hr
  have hgraph : (v, freeMomentumModulus ⟨v, hr⟩) ∈
      (absoluteMomentumPower (H := Spatial.Bosons.BosonicFockSpace) 1).graph := by
    rw [← freeMomentumModulus_eq_absoluteMomentumPower]
    exact freeMomentumModulus.mem_graph ⟨v, hr⟩
  have hnorm := smoothCoreAbsoluteMomentum_norm_sq v
    (freeMomentumModulus ⟨v, hr⟩) (fun j => (-Complex.I) • d j)
    hgraph hg
  simpa only [norm_smul, norm_neg, Complex.norm_I, one_mul] using hnorm

/-- Direct coordinate-output version used for the unlocalized reference state. -/
theorem freeMomentumModulus_norm_sq_of_graph
    (v : Spatial.Bosons.ElectronPhononSpace) (hr : v ∈ freeMomentumModulus.domain)
    (d : Fin 3 → Spatial.Bosons.ElectronPhononSpace)
    (hg : ∀ j : Fin 3, (v, d j) ∈
      (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph) :
    ‖freeMomentumModulus ⟨v, hr⟩‖ ^ 2 =
      ∑ j : Fin 3, ‖d j‖ ^ 2 := by
  have hgraph : (v, freeMomentumModulus ⟨v, hr⟩) ∈
      (absoluteMomentumPower (H := Spatial.Bosons.BosonicFockSpace) 1).graph := by
    rw [← freeMomentumModulus_eq_absoluteMomentumPower]
    exact freeMomentumModulus.mem_graph ⟨v, hr⟩
  exact smoothCoreAbsoluteMomentum_norm_sq v (freeMomentumModulus ⟨v, hr⟩)
    d hgraph hg


end Spatial.Analysis
