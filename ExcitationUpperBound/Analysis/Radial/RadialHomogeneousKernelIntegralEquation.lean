import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelWronskian
import ExcitationUpperBound.Pekar.UnitChoquardWeakEquation

/-! Twice integrating the regular homogeneous radial flux gives its literal
Volterra equation, including the origin boundary value. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff Interval
namespace Spatial.Analysis

theorem radialHomogeneous_integral_equation_of_flux
    (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (hflux : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv v t)
      (r ^ 2 * ((1 - (pekarUnitChoquardPotential (r • momentumAxis 2)).re) * v r +
        radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v r)) r)
    {r : ℝ} (hr : 0 ≤ r) :
    v r = v 0 + ∫ s in (0 : ℝ)..r, radialVolterraKernel r s *
      ((1 - (pekarUnitChoquardPotential (s • momentumAxis 2)).re) * v s +
        radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v s) := by
  by_cases hrz : r = 0
  · subst r
    simp
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hrz)
  let N : ℝ → ℝ := fun s =>
    (1 - (pekarUnitChoquardPotential (s • momentumAxis 2)).re) * v s +
      radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v s
  have haxis : Continuous (fun s : ℝ => s • momentumAxis 2) := by fun_prop
  have hV : Continuous (fun s : ℝ => (pekarUnitChoquardPotential (s • momentumAxis 2)).re) :=
    Complex.continuous_re.comp (pekarUnitChoquardPotential_continuous.comp haxis)
  have hNc : ContinuousOn N (Ici 0) :=
    ((continuous_const.sub hV).mul hv.continuous).continuousOn.add
      (radialHomogeneousVolterraTerm_continuousOn _ _
        pekarUnitChoquardRadialProfile_continuous hv.continuous)
  have hi (k : ℕ) : IntervalIntegrable (fun s : ℝ => s ^ k * N s) volume 0 r :=
    ContinuousOn.intervalIntegrable_of_Icc hr
      ((continuous_id.pow k).continuousOn.mul (hNc.mono (fun s hs => hs.1)))
  have hv' : ContDiff ℝ ∞ (deriv v) := (contDiff_infty_iff_deriv.mp hv).2
  have hFc : Continuous (fun t : ℝ => t ^ 2 * deriv v t) :=
    (continuous_id.pow 2).mul hv'.continuous
  have hA := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hFc.continuousOn
    (fun s hs => hflux s hs.1) (hi 2)
  have hGc : Continuous (fun t : ℝ => t * deriv v t + v t) :=
    (continuous_id.mul hv'.continuous).add hv.continuous
  have hGd (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun t : ℝ => t * deriv v t + v t) (s * N s) s := by
    have hdF := ((hasDerivAt_id s).pow 2).mul (((hv'.differentiable (by simp)) s).hasDerivAt)
    have he := hdF.unique (hflux s hs)
    simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at he
    have hcoef : s * deriv (deriv v) s + 2 * deriv v s = s * N s := by
      apply mul_left_cancel₀ hs.ne'
      calc
        s * (s * deriv (deriv v) s + 2 * deriv v s) =
            2 * s * deriv v s + s ^ 2 * deriv (deriv v) s := by ring
        _ = s ^ 2 * N s := he
        _ = s * (s * N s) := by ring
    have hd := ((hasDerivAt_id s).mul (((hv'.differentiable (by simp)) s).hasDerivAt)).add
      (((hv.differentiable (by simp)) s).hasDerivAt)
    convert hd using 1
    · funext t
      simp only [Pi.add_apply, Pi.mul_apply, id_eq]
    · simp only [id_eq, one_mul]
      rw [← hcoef]
      ring
  have hB := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hGc.continuousOn
    (fun s hs => hGd s hs.1)
    (show IntervalIntegrable (fun s : ℝ => s * N s) volume 0 r from
      by simpa only [pow_one] using hi 1)
  have hkernel : (∫ s in (0 : ℝ)..r, radialVolterraKernel r s * N s) =
      (∫ s in (0 : ℝ)..r, s * N s) - (∫ s in (0 : ℝ)..r, s ^ 2 * N s) / r := by
    have h₁ : IntervalIntegrable (fun s : ℝ => s * N s) volume 0 r := by
      simpa only [pow_one] using hi 1
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub h₁ ((hi 2).div_const r)]
    apply intervalIntegral.integral_congr
    intro s hs
    unfold radialVolterraKernel
    ring
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_add, sub_zero] at hA hB
  change v r = v 0 + ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * N s
  rw [hkernel, hA, hB]
  field_simp [hrp.ne']
  <;> ring

end Spatial.Analysis
