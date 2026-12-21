import ExcitationUpperBound.Analysis.Radial.RadialVolterraWronskian

/-! Strict ordering of positive Volterra solutions follows from their exact
Wronskian and the first point of a compact bad set. -/
noncomputable section
open Set
open scoped ContDiff
namespace Spatial.Analysis

private lemma ratio_deriv_pos_of_prefix (p q : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv p t)
      (r ^ 2 * radialVolterraNonlinearity p r) r)
    (hqf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv q t)
      (r ^ 2 * radialVolterraNonlinearity q r) r)
    {r : ℝ} (hr : 0 < r) (hqr : 0 < q r)
    (hpre : ∀ s ∈ Ioo 0 r, 0 < q s ∧ q s < p s) :
    0 < deriv (fun s : ℝ => p s / q s) r := by
  have hH := radialVolterraWronskian_pos_of_prefix p q hp hq hpf hqf hr hpre
  have hn : 0 < deriv p r * q r - p r * deriv q r := by
    apply (mul_pos_iff_of_pos_left (sq_pos_of_pos hr)).mp
    convert hH using 1
    unfold radialVolterraWronskian
    ring
  have hd := (((hp.differentiable (by simp)) r).hasDerivAt).div
    (((hq.differentiable (by simp)) r).hasDerivAt) hqr.ne'
  change HasDerivAt (fun s : ℝ => p s / q s) _ r at hd
  rw [hd.deriv]
  exact div_pos hn (sq_pos_of_pos hqr)

/-- Different positive initial values strictly order the existing regular
solutions at every nonnegative radius. -/
theorem radialVolterra_strict_comparison (p q : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv p t)
      (r ^ 2 * radialVolterraNonlinearity p r) r)
    (hqf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv q t)
      (r ^ 2 * radialVolterraNonlinearity q r) r)
    (hqpos : ∀ r : ℝ, 0 ≤ r → 0 < q r) (hzero : q 0 < p 0) :
    ∀ r : ℝ, 0 ≤ r → q r < p r := by
  intro R hR
  by_contra hbad
  have hbadR : p R ≤ q R := le_of_not_gt hbad
  let S : Set ℝ := Icc 0 R ∩ {r | p r ≤ q r}
  have hS : IsCompact S := isCompact_Icc.inter_right
    (isClosed_le hp.continuous hq.continuous)
  have hSne : S.Nonempty := ⟨R, ⟨⟨hR, le_rfl⟩, hbadR⟩⟩
  obtain ⟨t, ht, hmin⟩ := hS.exists_isMinOn hSne continuous_id.continuousOn
  have ht0 : 0 ≤ t := ht.1.1
  have htp : 0 < t := by
    by_contra hn
    have he : t = 0 := le_antisymm (le_of_not_gt hn) ht0
    have hh := ht.2
    rw [he] at hh
    exact (not_le_of_gt hzero) hh
  have hpre : ∀ s ∈ Ico 0 t, q s < p s := by
    intro s hs
    by_contra hh
    have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, le_of_not_gt hh⟩
    exact (not_le_of_gt hs.2) (hmin hsS)
  have hratio : StrictMonoOn (fun r : ℝ => p r / q r) (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      (hp.continuous.continuousOn.div hq.continuous.continuousOn
        (fun s hs => (hqpos s hs.1).ne'))
    intro s hs
    have hs' : s ∈ Ioo 0 t := by simpa only [interior_Icc] using hs
    apply ratio_deriv_pos_of_prefix p q hp hq hpf hqf hs'.1 (hqpos s hs'.1.le)
    intro z hz
    exact ⟨hqpos z hz.1.le, hpre z ⟨hz.1.le, hz.2.trans hs'.2⟩⟩
  have hr := hratio (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, htp.le⟩)
    (show t ∈ Icc 0 t from ⟨htp.le, le_rfl⟩) htp
  have hrat0 : 1 < p 0 / q 0 := (one_lt_div (hqpos 0 le_rfl)).mpr hzero
  have hqt : q t < p t := (one_lt_div (hqpos t ht0)).mp (hrat0.trans hr)
  exact (not_le_of_gt hqt) ht.2

/-- Strict solution ordering gives strict ordering of the actual potentials. -/
theorem radialVolterra_potential_strict_comparison (p q : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv p t)
      (r ^ 2 * radialVolterraNonlinearity p r) r)
    (hqf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv q t)
      (r ^ 2 * radialVolterraNonlinearity q r) r)
    (hqpos : ∀ r : ℝ, 0 ≤ r → 0 < q r) (hzero : q 0 < p 0)
    {r : ℝ} (hr : 0 < r) : radialVolterraPotential q r < radialVolterraPotential p r := by
  apply radialVolterraPotential_lt p q hp.continuous hq.continuous hr
  intro s hs
  exact ⟨hqpos s hs.1.le, radialVolterra_strict_comparison p q hp hq hpf hqf hqpos hzero s hs.1.le⟩

end Spatial.Analysis
