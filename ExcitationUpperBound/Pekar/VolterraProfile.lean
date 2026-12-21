import ExcitationUpperBound.Analysis.Radial.RadialVolterraComparison

/-! The solution-dependent initial-value normalization of the actual Pekar
radial profile. The original physical Coulomb coefficient remains 1/(2π). -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff Interval
namespace Spatial.Analysis

def pekarVolterraGap (u : SobolevRealWeakSpace 1) : ℝ :=
  pekarRadialPotentialProfile u 0 - (-3 * pekarMassEnergy 1)

def pekarVolterraScale (u : SobolevRealWeakSpace 1) : ℝ :=
  (Real.sqrt (pekarVolterraGap u))⁻¹

def pekarVolterraProfile (u : SobolevRealWeakSpace 1) (r : ℝ) : ℝ :=
  (Real.sqrt (1 / (2 * Real.pi)) * pekarVolterraScale u ^ 2) *
    pekarRadialElectronProfile u (pekarVolterraScale u * r)

lemma pekarVolterraGap_pos (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) :
    0 < pekarVolterraGap u :=
  sub_pos.mpr (pekarRadialPotentialProfile_zero_gt_mu u hmass henergy hpos)

lemma pekarVolterraScale_pos (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) :
    0 < pekarVolterraScale u :=
  inv_pos.mpr (Real.sqrt_pos.mpr (pekarVolterraGap_pos u hmass henergy hpos))

lemma pekarVolterraScale_normalization (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) :
    pekarVolterraScale u ^ 2 *
      (-3 * pekarMassEnergy 1 - pekarRadialPotentialProfile u 0) = -1 := by
  have hd := pekarVolterraGap_pos u hmass henergy hpos
  have hs := Real.sq_sqrt hd.le
  have hsn : Real.sqrt (pekarVolterraGap u) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have he : -3 * pekarMassEnergy 1 - pekarRadialPotentialProfile u 0 =
      -pekarVolterraGap u := by unfold pekarVolterraGap; ring
  rw [he]
  change (Real.sqrt (pekarVolterraGap u))⁻¹ ^ 2 * (-pekarVolterraGap u) = -1
  field_simp [hsn]
  nlinarith [hs]

lemma pekarVolterraProfile_contDiff (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1) :
    ContDiff ℝ ∞ (pekarVolterraProfile u) := by
  have hcomp : ContDiff ℝ ∞ (fun s : ℝ =>
      pekarRadialElectronProfile u (pekarVolterraScale u * s)) :=
    (pekarRadialElectronProfile_contDiff u hmass henergy).comp
      (show ContDiff ℝ ∞ (fun s : ℝ => pekarVolterraScale u * s) from
        contDiff_const.mul contDiff_id)
  exact (show ContDiff ℝ ∞ (fun _ : ℝ =>
    Real.sqrt (1 / (2 * Real.pi)) * pekarVolterraScale u ^ 2) from contDiff_const).mul hcomp

lemma pekarVolterraProfile_pos (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) (r : ℝ) :
    0 < pekarVolterraProfile u r := by
  exact mul_pos
    (mul_pos (Real.sqrt_pos.mpr (by positivity))
      (sq_pos_of_pos (pekarVolterraScale_pos u hmass henergy hpos)))
    (pekarRadialElectronProfile_pos u hmass hpos _)

/-- The factor 2π converts the original physical potential drop to the
source's Volterra potential with coefficient 4π. -/
theorem pekarRadialElectronProfile_volterraPotential (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    {r : ℝ} (hr : 0 ≤ r) :
    radialVolterraPotential (pekarRadialElectronProfile u) r =
      2 * Real.pi * (pekarRadialPotentialProfile u 0 - pekarRadialPotentialProfile u r) := by
  by_cases hrz : r = 0
  · subst r
    simp [radialVolterraPotential_zero]
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hrz)
  have ht := newton_radial_first_tail (pekarRadialDensityProfile_continuous u).measurable
    (fun s _ => pekarRadialDensityProfile_nonneg u s)
    (pekarRadialDensityProfile_memLp_one u hmass henergy hpos)
    (pekarRadialDensityProfile_memLp_three u hmass henergy hpos) hrp
  rw [radialVolterraPotential_eq_accumulated _ (pekarRadialElectronProfile_continuous u),
    pekarRadialPotentialProfile_zero u hmass henergy hpos,
    pekarRadialPotentialProfile_newton u hmass henergy hpos hrp, ht]
  change 4 * Real.pi * ((∫ s in (0 : ℝ)..r, s * pekarRadialDensityProfile u s) -
      (∫ s in (0 : ℝ)..r, s ^ 2 * pekarRadialDensityProfile u s) / r) = _
  ring

end Spatial.Analysis
