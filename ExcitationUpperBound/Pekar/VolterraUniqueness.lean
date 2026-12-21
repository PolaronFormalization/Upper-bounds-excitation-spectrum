import ExcitationUpperBound.Pekar.VolterraWeakEquation
import ExcitationUpperBound.Analysis.Radial.RadialVolterraCrossTesting

/-! Uniqueness of the actual normalized Pekar Volterra profiles. Unequal
initial values are ruled out by genuine L² weak cross-testing; equal
initial values are handled by the proved finite-subdivision uniqueness. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

private lemma pekarVolterraProfile_initial_not_lt (u v : SobolevRealWeakSpace 1)
    (hmassu : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyu : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hposu : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (hmassv : ‖v.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyv : pekarElectronEnergy (SobolevRealWeakSpace.toComplex v) = pekarMassEnergy 1)
    (hposv : ∀ᵐ x ∂volume, 0 ≤ (v.val (SobolevMultiIndex.zero 1) x).re)
    (hlt : pekarVolterraProfile u 0 < pekarVolterraProfile v 0) : False := by
  obtain ⟨pu, fu, hpu, hfu, hwu⟩ := exists_pekarVolterra_weak_solution u hmassu henergyu hposu
  obtain ⟨pv, fv, hpv, hfv, hwv⟩ := exists_pekarVolterra_weak_solution v hmassv henergyv hposv
  apply radialVolterra_cross_testing_contradiction pv pu fv fu
    (fun x => pekarVolterraProfile v ‖x‖) (fun x => pekarVolterraProfile u ‖x‖)
    (fun x => radialVolterraPotential (pekarVolterraProfile v) ‖x‖)
    (fun x => radialVolterraPotential (pekarVolterraProfile u) ‖x‖)
    hwv hwu hpv hpu hfv hfu
    (fun x => pekarVolterraProfile_pos v hmassv henergyv hposv ‖x‖)
    (fun x => pekarVolterraProfile_pos u hmassu henergyu hposu ‖x‖)
  intro x hx
  exact radialVolterra_potential_strict_comparison
    (pekarVolterraProfile v) (pekarVolterraProfile u)
    (pekarVolterraProfile_contDiff v hmassv henergyv)
    (pekarVolterraProfile_contDiff u hmassu henergyu)
    (fun r hr => pekarVolterraProfile_flux_hasDerivAt v hmassv henergyv hposv hr)
    (fun r hr => pekarVolterraProfile_flux_hasDerivAt u hmassu henergyu hposu hr)
    (fun r _ => pekarVolterraProfile_pos u hmassu henergyu hposu r)
    hlt (norm_pos_iff.mpr hx)

/-- The actual normalized radial Volterra profile is independent of the
chosen real nonnegative normalized Pekar minimizer. -/
theorem pekarVolterraProfile_eq (u v : SobolevRealWeakSpace 1)
    (hmassu : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyu : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hposu : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (hmassv : ‖v.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyv : pekarElectronEnergy (SobolevRealWeakSpace.toComplex v) = pekarMassEnergy 1)
    (hposv : ∀ᵐ x ∂volume, 0 ≤ (v.val (SobolevMultiIndex.zero 1) x).re) :
    EqOn (pekarVolterraProfile u) (pekarVolterraProfile v) (Ici 0) := by
  have hzero : pekarVolterraProfile u 0 = pekarVolterraProfile v 0 := by
    rcases lt_trichotomy (pekarVolterraProfile u 0) (pekarVolterraProfile v 0) with h | h | h
    · exact (pekarVolterraProfile_initial_not_lt u v hmassu henergyu hposu hmassv henergyv hposv h).elim
    · exact h
    · exact (pekarVolterraProfile_initial_not_lt v u hmassv henergyv hposv hmassu henergyu hposu h).elim
  exact radialVolterra_flux_unique (pekarVolterraProfile u) (pekarVolterraProfile v)
    (pekarVolterraProfile_contDiff u hmassu henergyu)
    (pekarVolterraProfile_contDiff v hmassv henergyv)
    (fun r hr => pekarVolterraProfile_flux_hasDerivAt u hmassu henergyu hposu hr)
    (fun r hr => pekarVolterraProfile_flux_hasDerivAt v hmassv henergyv hposv hr)
    hzero

end Spatial.Analysis
