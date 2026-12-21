import ExcitationUpperBound.Pekar.Radial.RadialPotentialDecay
import ExcitationUpperBound.Pekar.VolterraEquation
import ExcitationUpperBound.Analysis.Radial.RadialVolterraContinuation

/-! Recover the original solution-dependent radial scale from a common
normalized Volterra profile. The fixed Pekar Euler multiplier is retained. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Spatial.Analysis

private theorem pekarVolterraPotential_tendsto_atTop (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) :
    Tendsto (radialVolterraPotential (pekarVolterraProfile u)) atTop
      (𝓝 (pekarVolterraScale u ^ 2 * pekarRadialPotentialProfile u 0)) := by
  let t := pekarVolterraScale u
  have ht : 0 < t := pekarVolterraScale_pos u hmass henergy hpos
  have htr : Tendsto (fun r : ℝ => t * r) atTop atTop :=
    tendsto_id.const_mul_atTop ht
  have hv := (pekarRadialPotentialProfile_tendsto_zero u).comp htr
  have hh := (tendsto_const_nhds (x := pekarRadialPotentialProfile u 0)).sub hv
  have hh' := hh.const_mul (t ^ 2)
  have he : (fun r : ℝ => radialVolterraPotential (pekarVolterraProfile u) r) =ᶠ[atTop]
      (fun r => t ^ 2 * (pekarRadialPotentialProfile u 0 - pekarRadialPotentialProfile u (t * r))) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact pekarVolterraProfile_potential u hmass henergy hpos hr
  have h := hh'.congr' he.symm
  simpa only [sub_zero] using h

theorem pekarVolterraScale_eq_of_profiles_eq
    (u v : SobolevRealWeakSpace 1)
    (hmu : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (heu : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpu : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (hmv : ‖v.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (hev : pekarElectronEnergy (SobolevRealWeakSpace.toComplex v) = pekarMassEnergy 1)
    (hpv : ∀ᵐ x ∂volume, 0 ≤ (v.val (SobolevMultiIndex.zero 1) x).re)
    (heq : EqOn (pekarVolterraProfile u) (pekarVolterraProfile v) (Ici 0)) :
    pekarVolterraScale u = pekarVolterraScale v := by
  have hW : (fun r : ℝ => radialVolterraPotential (pekarVolterraProfile u) r) =ᶠ[atTop]
      (fun r => radialVolterraPotential (pekarVolterraProfile v) r) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    apply radialVolterraPotential_congr_prefix _ _ hr ⟨hr, le_refl r⟩
    intro s hs
    exact heq hs.1
  have hlimu := pekarVolterraPotential_tendsto_atTop u hmu heu hpu
  have hlimv := pekarVolterraPotential_tendsto_atTop v hmv hev hpv
  have hlimv' := hlimv.congr' hW.symm
  have hlim : pekarVolterraScale u ^ 2 * pekarRadialPotentialProfile u 0 =
      pekarVolterraScale v ^ 2 * pekarRadialPotentialProfile v 0 :=
    tendsto_nhds_unique hlimu hlimv'
  have hnu := pekarVolterraScale_normalization u hmu heu hpu
  have hnv := pekarVolterraScale_normalization v hmv hev hpv
  have hμ : 0 < -3 * pekarMassEnergy 1 := by linarith [pekarMassEnergy_one_neg]
  have hsq : pekarVolterraScale u ^ 2 = pekarVolterraScale v ^ 2 := by
    nlinarith [hlim, hnu, hnv]
  nlinarith [hsq, pekarVolterraScale_pos u hmu heu hpu,
    pekarVolterraScale_pos v hmv hev hpv]

end Spatial.Analysis
