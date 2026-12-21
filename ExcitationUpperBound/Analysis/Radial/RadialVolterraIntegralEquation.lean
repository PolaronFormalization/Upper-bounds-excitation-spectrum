import ExcitationUpperBound.Analysis.Radial.RadialVolterraContraction

/-! Integration of the actual flux equation gives the literal Volterra
integral equation. Only regular existing profiles are considered; no
existence theorem for a singular ODE is used. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff Interval
namespace Spatial.Analysis

private lemma nonlinearity_moment_intervalIntegrable (q : ℝ → ℝ) (hq : Continuous q)
    (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    IntervalIntegrable (fun s : ℝ => s ^ k * radialVolterraNonlinearity q s) volume 0 r := by
  apply ContinuousOn.intervalIntegrable_of_Icc hr
  exact (continuous_id.pow k).continuousOn.mul
    ((radialVolterraNonlinearity_continuousOn q hq).mono (fun s hs => hs.1))

lemma radialVolterraIntegral_eq_accumulated (q : ℝ → ℝ) (hq : Continuous q)
    {r : ℝ} (hr : 0 ≤ r) :
    radialVolterraIntegral q r =
      (∫ s in (0 : ℝ)..r, s * radialVolterraNonlinearity q s) -
        (∫ s in (0 : ℝ)..r, s ^ 2 * radialVolterraNonlinearity q s) / r := by
  have hF : IntervalIntegrable (fun s : ℝ => s * radialVolterraNonlinearity q s) volume 0 r := by
    simpa only [pow_one] using nonlinearity_moment_intervalIntegrable q hq 1 hr
  have hG : IntervalIntegrable (fun s : ℝ => s ^ 2 * radialVolterraNonlinearity q s / r) volume 0 r :=
    (nonlinearity_moment_intervalIntegrable q hq 2 hr).div_const r
  unfold radialVolterraIntegral
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub hF hG]
  apply intervalIntegral.integral_congr
  intro s hs
  unfold radialVolterraKernel
  ring

/-- The exact source Volterra equation follows from its regular radial flux
ODE, by applying ordinary FTC to r²q' and rq'+q. -/
theorem radialVolterra_integral_equation_of_flux (q : ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q)
    (hflux : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv q t)
      (r ^ 2 * radialVolterraNonlinearity q r) r)
    {r : ℝ} (hr : 0 ≤ r) :
    q r = q 0 + radialVolterraIntegral q r := by
  by_cases hr0 : r = 0
  · subst r
    simp [radialVolterraIntegral]
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  have hq' : ContDiff ℝ ∞ (deriv q) := (contDiff_infty_iff_deriv.mp hq).2
  have hdq (s : ℝ) : HasDerivAt q (deriv q s) s :=
    ((hq.differentiable (by simp)) s).hasDerivAt
  have hdq' (s : ℝ) : HasDerivAt (deriv q) (deriv (deriv q) s) s :=
    ((hq'.differentiable (by simp)) s).hasDerivAt
  have hFcont : Continuous (fun t : ℝ => t ^ 2 * deriv q t) :=
    (continuous_id.pow 2).mul hq'.continuous
  have hA := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hFcont.continuousOn
    (fun s hs => hflux s hs.1) (nonlinearity_moment_intervalIntegrable q hq.continuous 2 hr)
  have hGcont : Continuous (fun t : ℝ => t * deriv q t + q t) :=
    (continuous_id.mul hq'.continuous).add hq.continuous
  have hGderiv (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun t : ℝ => t * deriv q t + q t)
        (s * radialVolterraNonlinearity q s) s := by
    have hdF := ((hasDerivAt_id s).pow 2).mul (hdq' s)
    simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, pow_one, mul_one] at hdF
    have he := hdF.unique (hflux s hs)
    have hcoef : s * deriv (deriv q) s + 2 * deriv q s =
        s * radialVolterraNonlinearity q s := by
      apply mul_left_cancel₀ hs.ne'
      calc
        s * (s * deriv (deriv q) s + 2 * deriv q s) =
            2 * s * deriv q s + s ^ 2 * deriv (deriv q) s := by ring
        _ = s ^ 2 * radialVolterraNonlinearity q s := by
          simpa only [Nat.reduceSub, pow_one] using he
        _ = s * (s * radialVolterraNonlinearity q s) := by ring
    have hdG := (((hasDerivAt_id s).mul (hdq' s)).add (hdq s))
    convert hdG using 1 <;> first | rfl | skip
    simp only [id_eq, one_mul]
    rw [← hcoef]
    ring
  have hB := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hGcont.continuousOn
    (fun s hs => hGderiv s hs.1)
    (show IntervalIntegrable (fun s : ℝ => s * radialVolterraNonlinearity q s) volume 0 r from
      by simpa only [pow_one] using nonlinearity_moment_intervalIntegrable q hq.continuous 1 hr)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_add, sub_zero] at hA hB
  rw [radialVolterraIntegral_eq_accumulated q hq.continuous hr, hA, hB]
  field_simp [hrp.ne']
  <;> ring

end Spatial.Analysis
