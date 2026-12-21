import ExcitationUpperBound.Pekar.Radial.RadialDecay
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The sign of the actual radial flux follows from the strict decrease of
its Newton potential and the vanishing positive electron profile. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace Spatial.Analysis

def pekarRadialElectronFlux (u : SobolevRealWeakSpace 1) (r : ℝ) : ℝ :=
  r ^ 2 * deriv (pekarRadialElectronProfile u) r

section
variable (u : SobolevRealWeakSpace 1)
variable (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
variable (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
variable (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
include hmass henergy hpos

private lemma potential_strictAnti : StrictAntiOn (pekarRadialPotentialProfile u) (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    (pekarRadialPotentialProfile_continuous u).continuousOn
  intro r hr
  have hr0 : 0 < r := by simpa only [interior_Ici, mem_Ioi] using hr
  exact pekarRadialPotentialProfile_deriv_neg u hmass henergy hpos hr0

private lemma flux_continuous : Continuous (pekarRadialElectronFlux u) := by
  have hd := (pekarRadialElectronProfile_contDiff u hmass henergy).continuous_deriv (by simp)
  exact (continuous_id.pow 2).mul hd

private lemma flux_deriv {r : ℝ} (hr : 0 < r) :
    deriv (pekarRadialElectronFlux u) r =
      r ^ 2 * (-3 * pekarMassEnergy 1 - pekarRadialPotentialProfile u r) *
        pekarRadialElectronProfile u r := by
  exact (pekarRadialElectronProfile_flux_hasDerivAt u hmass henergy hpos hr).deriv

/-- The physical radial flux is strictly negative at every positive radius. -/
theorem pekarRadialElectronFlux_neg {r : ℝ} (hr : 0 < r) :
    pekarRadialElectronFlux u r < 0 := by
  by_cases hV : -3 * pekarMassEnergy 1 ≤ pekarRadialPotentialProfile u r
  · have hf : StrictAntiOn (pekarRadialElectronFlux u) (Icc 0 r) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 r)
        (flux_continuous u hmass henergy hpos).continuousOn
      intro s hs
      have hs' : 0 < s ∧ s < r := by simpa only [interior_Icc, mem_Ioo] using hs
      have hVs := potential_strictAnti u hmass henergy hpos
        (show s ∈ Ici 0 from hs'.1.le) (show r ∈ Ici 0 from hr.le) hs'.2
      rw [flux_deriv u hmass henergy hpos hs'.1]
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (sq_pos_of_pos hs'.1) (by linarith))
        (pekarRadialElectronProfile_pos u hmass hpos s)
    have hh := hf (show (0 : ℝ) ∈ Icc 0 r by simp [hr.le])
      (show r ∈ Icc 0 r by simp [hr.le]) hr
    simpa only [pekarRadialElectronFlux, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using hh
  · by_contra hnonneg
    have hfr : 0 ≤ pekarRadialElectronFlux u r := le_of_not_gt hnonneg
    have hf : StrictMonoOn (pekarRadialElectronFlux u) (Ici r) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici r)
        (flux_continuous u hmass henergy hpos).continuousOn
      intro s hs
      have hrs : r < s := by simpa only [interior_Ici, mem_Ioi] using hs
      have hs0 := lt_trans hr hrs
      have hVs := potential_strictAnti u hmass henergy hpos
        (show r ∈ Ici 0 from hr.le) (show s ∈ Ici 0 from hs0.le) hrs
      rw [flux_deriv u hmass henergy hpos hs0]
      exact mul_pos (mul_pos (sq_pos_of_pos hs0) (by linarith))
        (pekarRadialElectronProfile_pos u hmass hpos s)
    have hQ : StrictMonoOn (pekarRadialElectronProfile u) (Ici r) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici r)
        (pekarRadialElectronProfile_continuous u).continuousOn
      intro s hs
      have hrs : r < s := by simpa only [interior_Ici, mem_Ioi] using hs
      have hs0 := lt_trans hr hrs
      have hfs := hf (show r ∈ Ici r by simpa only [Set.mem_Ici] using (le_refl r))
        (show s ∈ Ici r from hrs.le) hrs
      have hfspos : 0 < s ^ 2 * deriv (pekarRadialElectronProfile u) s :=
        lt_of_le_of_lt hfr hfs
      exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hs0)).mp hfspos
    have hb : ∀ᶠ s : ℝ in atTop,
        pekarRadialElectronProfile u r ≤ pekarRadialElectronProfile u s := by
      filter_upwards [eventually_ge_atTop r] with s hs
      exact hQ.monotoneOn (show r ∈ Ici r by simpa only [Set.mem_Ici] using (le_refl r)) hs hs
    have hz : pekarRadialElectronProfile u r ≤ 0 :=
      ge_of_tendsto (pekarRadialElectronProfile_tendsto_zero u hmass henergy) hb
    exact (not_le_of_gt (pekarRadialElectronProfile_pos u hmass hpos r)) hz

theorem pekarRadialElectronProfile_deriv_neg {r : ℝ} (hr : 0 < r) :
    deriv (pekarRadialElectronProfile u) r < 0 := by
  have hf := pekarRadialElectronFlux_neg u hmass henergy hpos hr
  by_contra hd
  exact (not_le_of_gt hf) (mul_nonneg (sq_nonneg r) (le_of_not_gt hd))

/-- The central potential strictly exceeds the positive Euler multiplier. -/
theorem pekarRadialPotentialProfile_zero_gt_mu :
    -3 * pekarMassEnergy 1 < pekarRadialPotentialProfile u 0 := by
  by_contra hV
  have hV0 : pekarRadialPotentialProfile u 0 ≤ -3 * pekarMassEnergy 1 := le_of_not_gt hV
  have hf : StrictMonoOn (pekarRadialElectronFlux u) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      (flux_continuous u hmass henergy hpos).continuousOn
    intro s hs
    have hs0 : 0 < s := by simpa only [interior_Ici, mem_Ioi] using hs
    have hVs := potential_strictAnti u hmass henergy hpos
      (show (0 : ℝ) ∈ Ici 0 by simpa only [Set.mem_Ici] using (le_refl (0 : ℝ))) (show s ∈ Ici 0 from hs0.le) hs0
    rw [flux_deriv u hmass henergy hpos hs0]
    exact mul_pos (mul_pos (sq_pos_of_pos hs0) (by linarith))
      (pekarRadialElectronProfile_pos u hmass hpos s)
  have hh := hf (show (0 : ℝ) ∈ Ici 0 by simpa only [Set.mem_Ici] using (le_refl (0 : ℝ)))
    (show (1 : ℝ) ∈ Ici 0 by norm_num) (by norm_num : (0 : ℝ) < 1)
  have hfneg := pekarRadialElectronFlux_neg u hmass henergy hpos (by norm_num : (0 : ℝ) < 1)
  have hz : pekarRadialElectronFlux u 0 = 0 := by simp [pekarRadialElectronFlux]
  linarith

end
end Spatial.Analysis
