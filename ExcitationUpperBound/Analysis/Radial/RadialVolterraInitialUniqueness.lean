import ExcitationUpperBound.Analysis.Radial.RadialVolterraIntegralEquation

/-! Regular solutions of the actual radial Volterra ODE with equal initial
values coincide on a genuine positive interval. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace Spatial.Analysis

theorem radialVolterra_initial_unique (p q : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv p t)
      (r ^ 2 * radialVolterraNonlinearity p r) r)
    (hqf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv q t)
      (r ^ 2 * radialVolterraNonlinearity q r) r)
    (hzero : p 0 = q 0) :
    ∃ R : ℝ, 0 < R ∧ EqOn p q (Icc 0 R) := by
  obtain ⟨Bp, hBp⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hp.continuous.continuousOn
  obtain ⟨Bq, hBq⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hq.continuous.continuousOn
  let B : ℝ := max 0 (max Bp Bq)
  have hB : 0 ≤ B := le_max_left _ _
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, |p s| ≤ B ∧ |q s| ≤ B := by
    intro s hs
    constructor
    · have h := hBp s hs
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_left Bp Bq).trans (le_max_right 0 (max Bp Bq)))
    · have h := hBq s hs
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_right Bp Bq).trans (le_max_right 0 (max Bp Bq)))
  let c : ℝ → ℝ := fun R => R ^ 2 / 6 * (1 + 2 * Real.pi * R ^ 2 * B ^ 2)
  have hc : Continuous c := by dsimp only [c]; fun_prop
  have hc0 : c 0 < 1 := by simp [c]
  have hn : ∀ᶠ R : ℝ in 𝓝 0, c R < 1 := hc.continuousAt.eventually (Iio_mem_nhds hc0)
  obtain ⟨ε, hε, hεc⟩ := Metric.eventually_nhds_iff.mp hn
  let R : ℝ := min (ε / 2) 1
  have hR : 0 < R := lt_min (half_pos hε) (by norm_num)
  have hR1 : R ≤ 1 := min_le_right _ _
  have hRε : dist R 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hR]
    exact (min_le_left (ε / 2) 1).trans_lt (half_lt_self hε)
  refine ⟨R, hR, ?_⟩
  apply radialVolterra_eqOn_of_contraction p q hp.continuous hq.continuous hR.le hB
    (fun s hs => hb s ⟨hs.1, hs.2.trans hR1⟩) (hεc hRε) hzero
  · intro r hr
    exact radialVolterra_integral_equation_of_flux p hp hpf hr.1
  · intro r hr
    exact radialVolterra_integral_equation_of_flux q hq hqf hr.1

end Spatial.Analysis
