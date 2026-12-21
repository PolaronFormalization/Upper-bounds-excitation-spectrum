import ExcitationUpperBound.Pekar.VolterraUniqueness
import ExcitationUpperBound.Pekar.VolterraScaleRecovery

/-! Recover the original radial profiles after normalized Volterra
uniqueness. The solution-dependent dilation is recovered before it is
cancelled, so the original fixed Euler multiplier is preserved. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

/-- The actual original centered electron profiles coincide at nonnegative
radii for any two real nonnegative normalized Pekar minimizers. -/
theorem pekarRadialElectronProfile_eqOn (u v : SobolevRealWeakSpace 1)
    (hmassu : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyu : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hposu : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (hmassv : ‖v.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyv : pekarElectronEnergy (SobolevRealWeakSpace.toComplex v) = pekarMassEnergy 1)
    (hposv : ∀ᵐ x ∂volume, 0 ≤ (v.val (SobolevMultiIndex.zero 1) x).re) :
    EqOn (pekarRadialElectronProfile u) (pekarRadialElectronProfile v) (Ici 0) := by
  have hq := pekarVolterraProfile_eq u v hmassu henergyu hposu hmassv henergyv hposv
  have ht := pekarVolterraScale_eq_of_profiles_eq u v hmassu henergyu hposu hmassv henergyv hposv hq
  have htu := pekarVolterraScale_pos u hmassu henergyu hposu
  have hA : 0 < Real.sqrt (1 / (2 * Real.pi)) * pekarVolterraScale u ^ 2 :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (sq_pos_of_pos htu)
  intro r hr
  have he := hq (show r / pekarVolterraScale u ∈ Ici 0 from div_nonneg hr htu.le)
  unfold pekarVolterraProfile at he
  rw [← ht] at he
  have harg : pekarVolterraScale u * (r / pekarVolterraScale u) = r := by
    field_simp [htu.ne']
  rw [harg] at he
  exact mul_left_cancel₀ hA.ne' he

/-- The profiles also agree on the entire scalar line by the proved
centered reflection symmetry. -/
theorem pekarRadialElectronProfile_eq (u v : SobolevRealWeakSpace 1)
    (hmassu : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyu : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hposu : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (hmassv : ‖v.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyv : pekarElectronEnergy (SobolevRealWeakSpace.toComplex v) = pekarMassEnergy 1)
    (hposv : ∀ᵐ x ∂volume, 0 ≤ (v.val (SobolevMultiIndex.zero 1) x).re) :
    pekarRadialElectronProfile u = pekarRadialElectronProfile v := by
  have he := pekarRadialElectronProfile_eqOn u v hmassu henergyu hposu hmassv henergyv hposv
  funext r
  by_cases hr : 0 ≤ r
  · exact he hr
  · have hnr : 0 ≤ -r := neg_nonneg.mpr (le_of_not_ge hr)
    calc
      pekarRadialElectronProfile u r = pekarRadialElectronProfile u (-r) :=
        (pekarRadialElectronProfile_even u hmassu henergyu hposu r).symm
      _ = pekarRadialElectronProfile v (-r) := he hnr
      _ = pekarRadialElectronProfile v r :=
        pekarRadialElectronProfile_even v hmassv henergyv hposv r

/-- The same original ordinary complex representatives agree after
translation by their actual finite barycenters. -/
theorem pekarMinimizerRepresentative_centered_eq (u v : SobolevRealWeakSpace 1)
    (hmassu : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyu : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hposu : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (hmassv : ‖v.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyv : pekarElectronEnergy (SobolevRealWeakSpace.toComplex v) = pekarMassEnergy 1)
    (hposv : ∀ᵐ x ∂volume, 0 ≤ (v.val (SobolevMultiIndex.zero 1) x).re) :
    (fun x : Spatial.EuclideanSpace3 => pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u)
      (x + pekarMinimizerBarycenter u)) =
    (fun x => pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex v)
      (x + pekarMinimizerBarycenter v)) := by
  have hQ := pekarRadialElectronProfile_eq u v hmassu henergyu hposu hmassv henergyv hposv
  funext x
  apply Complex.ext
  · calc
      (pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u)
          (x + pekarMinimizerBarycenter u)).re = pekarRadialElectronProfile u ‖x‖ :=
        congrFun (pekar_centered_real_profile u hmassu henergyu hposu) x
      _ = pekarRadialElectronProfile v ‖x‖ := congrFun hQ ‖x‖
      _ = (pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex v)
          (x + pekarMinimizerBarycenter v)).re :=
        (congrFun (pekar_centered_real_profile v hmassv henergyv hposv) x).symm
  · exact (pekarMinimizerRepresentative_im (SobolevRealWeakSpace.toComplex u) hmassu
      (SobolevRealWeakSpace.coordinate_ae_real u (SobolevMultiIndex.zero 1)) hposu _).trans
        (pekarMinimizerRepresentative_im (SobolevRealWeakSpace.toComplex v) hmassv
          (SobolevRealWeakSpace.coordinate_ae_real v (SobolevMultiIndex.zero 1)) hposv _).symm

end Spatial.Analysis
