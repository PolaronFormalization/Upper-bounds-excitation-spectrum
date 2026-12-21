import ExcitationUpperBound.Analysis.Radial.RadialVolterraKernel

/-! Accumulated-integral representation and continuity of the exact Volterra
potential, including its nonsingular value at zero. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Interval
namespace Spatial.Analysis

lemma radialVolterraPotential_eq_accumulated (q : ℝ → ℝ) (hq : Continuous q) (r : ℝ) :
    radialVolterraPotential q r = 4 * Real.pi *
      ((∫ s in (0 : ℝ)..r, s * q s ^ 2) -
        (∫ s in (0 : ℝ)..r, s ^ 2 * q s ^ 2) / r) := by
  unfold radialVolterraPotential
  apply congrArg (fun z : ℝ => 4 * Real.pi * z)
  have hF : IntervalIntegrable (fun s : ℝ => s * q s ^ 2) volume 0 r :=
    (continuous_id.mul (hq.pow 2)).intervalIntegrable 0 r
  have hG : IntervalIntegrable (fun s : ℝ => s ^ 2 * q s ^ 2 / r) volume 0 r :=
    (((continuous_id.pow 2).mul (hq.pow 2)).div_const r).intervalIntegrable 0 r
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub hF hG]
  apply intervalIntegral.integral_congr
  intro s hs
  unfold radialVolterraKernel
  ring

lemma radialVolterraPotential_hasDerivAt (q : ℝ → ℝ) (hq : Continuous q)
    {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (radialVolterraPotential q)
      (4 * Real.pi * (∫ s in (0 : ℝ)..r, s ^ 2 * q s ^ 2) / r ^ 2) r := by
  have hd := (newton_radial_combination_hasDerivAt (fun s => q s ^ 2) (hq.pow 2) 0 r hr).neg
  have he : (fun t : ℝ => -((∫ s in (0 : ℝ)..t, s ^ 2 * q s ^ 2) / t + 0 -
      ∫ s in (0 : ℝ)..t, s * q s ^ 2)) =
      fun t => (∫ s in (0 : ℝ)..t, s * q s ^ 2) -
        (∫ s in (0 : ℝ)..t, s ^ 2 * q s ^ 2) / t := by
    funext t
    ring
  change HasDerivAt (fun t : ℝ => -((∫ s in (0 : ℝ)..t, s ^ 2 * q s ^ 2) / t + 0 -
    ∫ s in (0 : ℝ)..t, s * q s ^ 2)) _ r at hd
  rw [he] at hd
  have hd' := hd.const_mul (4 * Real.pi)
  have hf : (fun t : ℝ => 4 * Real.pi *
      ((∫ s in (0 : ℝ)..t, s * q s ^ 2) -
        (∫ s in (0 : ℝ)..t, s ^ 2 * q s ^ 2) / t)) = radialVolterraPotential q := by
    funext t
    exact (radialVolterraPotential_eq_accumulated q hq t).symm
  change HasDerivAt (fun t : ℝ => 4 * Real.pi *
    ((∫ s in (0 : ℝ)..t, s * q s ^ 2) -
      (∫ s in (0 : ℝ)..t, s ^ 2 * q s ^ 2) / t)) _ r at hd'
  rw [hf] at hd'
  convert hd' using 1
  ring

lemma radialVolterraPotential_continuousOn (q : ℝ → ℝ) (hq : Continuous q) :
    ContinuousOn (radialVolterraPotential q) (Ici 0) := by
  intro r hr
  by_cases hr0 : r = 0
  · subst r
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
      hq.continuousOn
    let B : ℝ := max C 0
    have hB : 0 ≤ B := le_max_right _ _
    have hb : ∀ s ∈ Icc (0 : ℝ) 1, |q s| ≤ B := by
      intro s hs
      have hCs : |q s| ≤ C := by simpa only [Real.norm_eq_abs] using hC s hs
      exact hCs.trans (le_max_left C 0)
    have ht : Tendsto (fun r : ℝ => (2 * Real.pi / 3) * r ^ 2 * B ^ 2)
        (𝓝[Ici 0] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => (2 * Real.pi / 3) * r ^ 2 * B ^ 2) := by fun_prop
      have ht' : Tendsto (fun r : ℝ => (2 * Real.pi / 3) * r ^ 2 * B ^ 2)
          (𝓝[Ici 0] 0) (𝓝 ((2 * Real.pi / 3) * (0 : ℝ) ^ 2 * B ^ 2)) :=
        hc.continuousAt.continuousWithinAt
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul] using ht' 
    have hlim : Tendsto (radialVolterraPotential q) (𝓝[Ici 0] 0) (𝓝 0) := by
      apply squeeze_zero' ?_ ?_ ht
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact radialVolterraPotential_nonneg q ht
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht ht1
        exact radialVolterraPotential_le q hq ht hB (fun s hs => hb s ⟨hs.1, hs.2.trans ht1.le⟩)
    simpa only [ContinuousWithinAt, radialVolterraPotential_zero] using hlim
  · exact (radialVolterraPotential_hasDerivAt q hq hr0).continuousAt.continuousWithinAt

end Spatial.Analysis
