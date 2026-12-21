import ExcitationUpperBound.Analysis.Radial.RadialVolterraUniqueness

/-! The exact Wronskian identity for existing regular Volterra solutions.
All terms are ordinary finite-interval integrals. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff Interval
namespace Spatial.Analysis

def radialVolterraWronskian (p q : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ 2 * (q r * deriv p r - deriv q r * p r)

lemma radialVolterraWronskian_hasDerivAt (p q : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv p t)
      (r ^ 2 * radialVolterraNonlinearity p r) r)
    (hqf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv q t)
      (r ^ 2 * radialVolterraNonlinearity q r) r)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialVolterraWronskian p q)
      (r ^ 2 * p r * q r * (radialVolterraPotential p r - radialVolterraPotential q r)) r := by
  have hpd := ((hp.differentiable (by simp)) r).hasDerivAt
  have hqd := ((hq.differentiable (by simp)) r).hasDerivAt
  have hd := ((hpf r hr).mul hqd).sub ((hqf r hr).mul hpd)
  convert hd using 1
  · funext t
    change t ^ 2 * (q t * deriv p t - deriv q t * p t) =
      (t ^ 2 * deriv p t) * q t - (t ^ 2 * deriv q t) * p t
    ring
  · simp only [radialVolterraNonlinearity]
    ring

/-- Source Wronskian integral, including the literal zero boundary value. -/
theorem radialVolterraWronskian_eq_integral (p q : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv p t)
      (r ^ 2 * radialVolterraNonlinearity p r) r)
    (hqf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv q t)
      (r ^ 2 * radialVolterraNonlinearity q r) r)
    {r : ℝ} (hr : 0 ≤ r) :
    radialVolterraWronskian p q r = ∫ s in (0 : ℝ)..r,
      s ^ 2 * p s * q s * (radialVolterraPotential p s - radialVolterraPotential q s) := by
  have hpd : Continuous (deriv p) := hp.continuous_deriv (by simp)
  have hqd : Continuous (deriv q) := hq.continuous_deriv (by simp)
  have hH : Continuous (radialVolterraWronskian p q) :=
    (continuous_id.pow 2).mul ((hq.continuous.mul hpd).sub (hqd.mul hp.continuous))
  have hF : ContinuousOn (fun s : ℝ => s ^ 2 * p s * q s *
      (radialVolterraPotential p s - radialVolterraPotential q s)) (Ici 0) :=
    (((continuous_id.pow 2).mul hp.continuous).mul hq.continuous).continuousOn.mul
      ((radialVolterraPotential_continuousOn p hp.continuous).sub
        (radialVolterraPotential_continuousOn q hq.continuous))
  have hI : IntervalIntegrable (fun s : ℝ => s ^ 2 * p s * q s *
      (radialVolterraPotential p s - radialVolterraPotential q s)) volume 0 r :=
    ContinuousOn.intervalIntegrable_of_Icc hr (hF.mono (fun s hs => hs.1))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hH.continuousOn
    (fun s hs => radialVolterraWronskian_hasDerivAt p q hp hq hpf hqf hs.1) hI
  simpa only [radialVolterraWronskian, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, sub_zero]
    using he.symm

/-- A strictly ordered positive prefix has a strictly positive Wronskian. -/
theorem radialVolterraWronskian_pos_of_prefix (p q : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv p t)
      (r ^ 2 * radialVolterraNonlinearity p r) r)
    (hqf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv q t)
      (r ^ 2 * radialVolterraNonlinearity q r) r)
    {r : ℝ} (hr : 0 < r) (hpre : ∀ s ∈ Ioo 0 r, 0 < q s ∧ q s < p s) :
    0 < radialVolterraWronskian p q r := by
  rw [radialVolterraWronskian_eq_integral p q hp hq hpf hqf hr.le]
  have hF : ContinuousOn (fun s : ℝ => s ^ 2 * p s * q s *
      (radialVolterraPotential p s - radialVolterraPotential q s)) (Ici 0) :=
    (((continuous_id.pow 2).mul hp.continuous).mul hq.continuous).continuousOn.mul
      ((radialVolterraPotential_continuousOn p hp.continuous).sub
        (radialVolterraPotential_continuousOn q hq.continuous))
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (ContinuousOn.intervalIntegrable_of_Icc hr.le (hF.mono (fun s hs => hs.1)))
  · intro s hs
    have hpq := hpre s hs
    have hW := radialVolterraPotential_lt p q hp.continuous hq.continuous hs.1
      (fun t ht => hpre t ⟨ht.1, ht.2.trans hs.2⟩)
    exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos hs.1) (hpq.1.trans hpq.2)) hpq.1)
      (sub_pos.mpr hW)
  · exact hr

end Spatial.Analysis
