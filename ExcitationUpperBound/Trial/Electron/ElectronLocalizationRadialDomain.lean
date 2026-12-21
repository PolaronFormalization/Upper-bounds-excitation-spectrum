import ExcitationUpperBound.Trial.Electron.ElectronLocalizationCoordinates
import StrongCoupling.Spatial.Analysis.SmoothTensorCore
import StrongCoupling.Spatial.Fock.MomentumCommutators

/-! The actual radial momentum domain of almost every electron-localized
original-space vector, derived from the three coordinate graphs. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

private lemma freeMomentumModulus_graph_iff_absoluteMomentumPower
    (u v : Spatial.Bosons.ElectronPhononSpace) :
    (u,v) ∈ freeMomentumModulus.graph ↔
      (u,v) ∈ (absoluteMomentumPower (H := Spatial.Bosons.BosonicFockSpace) 1).graph := by
  unfold freeMomentumModulus absoluteMomentumPower fourierMultiplier
  rw [commutatorPhysicalMultiplier_graph, Spatial.Operators.unitaryTransport_graph_iff,
    realMultiplier_graph_ae, commutatorCoordinate_multiplier_ae]
  simp_rw [commutatorFourier_coordinate]
  simp only [Real.rpow_one]

/-- The radial physical sector momentum is the same closed operator as the
original Fock-valued Fourier modulus. -/
theorem freeMomentumModulus_eq_absoluteMomentumPower :
    freeMomentumModulus = absoluteMomentumPower (H := Spatial.Bosons.BosonicFockSpace) 1 := by
  apply LinearPMap.ext
  · ext u
    rw [LinearPMap.mem_domain_iff, LinearPMap.mem_domain_iff]
    exact exists_congr (fun v => freeMomentumModulus_graph_iff_absoluteMomentumPower u v)
  · intro u hu hv
    exact (absoluteMomentumPower (H := Spatial.Bosons.BosonicFockSpace) 1).mem_graph_snd_inj
      ((freeMomentumModulus_graph_iff_absoluteMomentumPower u _).mp
        (freeMomentumModulus.mem_graph ⟨u, hu⟩))
      ((absoluteMomentumPower (H := Spatial.Bosons.BosonicFockSpace) 1).mem_graph ⟨u, hv⟩) rfl

/-- Every localized free-form vector has genuine radial electron momentum at
almost every center, obtained from its three original coordinate graphs. -/
theorem electronLocalization_form_radial_domain_ae (L : ℝ) (hL : 0 < L)
    (u : Spatial.Bosons.FreeFormDomain) :
    ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      electronLocalization L y u.val ∈ freeMomentumModulus.domain := by
  obtain ⟨d, hgraph, _⟩ := electronLocalization_form_center_kinetic_coordinates L hL u
  filter_upwards [hgraph] with y hy
  have hr : electronLocalization L y u.val ∈
      (absoluteMomentumPower (H := Spatial.Bosons.BosonicFockSpace) 1).domain :=
    smoothCoreFirst_domain_reverse (electronLocalization L y u.val)
      (fun j => (-Complex.I) • d j y) hy
  simpa only [freeMomentumModulus_eq_absoluteMomentumPower] using hr

end Spatial.Analysis
