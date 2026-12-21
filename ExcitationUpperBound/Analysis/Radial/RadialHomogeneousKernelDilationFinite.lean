import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelDilationMoment

/-! The two finite Newton moments of the actual dilation response. The
identity is ordinary FTC with explicit zero boundary at the origin. -/
noncomputable section
open MeasureTheory
open scoped Interval ContDiff
namespace Spatial.Analysis

lemma pekarUnitDilationRadialProfile_contDiff : ContDiff ℝ ∞ pekarUnitDilationRadialProfile :=
  (contDiff_const.mul pekarUnitChoquardRadialProfile_contDiff).add
    (contDiff_id.mul (contDiff_infty_iff_deriv.mp pekarUnitChoquardRadialProfile_contDiff).2)

/-- At m=1 and m=2 these are exactly the finite moments entering Newton's
formula for C(QR). -/
theorem pekarUnitDilationRadialProfile_finite_moment (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ s in (0 : ℝ)..r, s ^ m * pekarUnitChoquardRadialProfile s * pekarUnitDilationRadialProfile s) =
      r ^ (m + 1) * pekarUnitChoquardRadialProfile r ^ 2 / 2 +
        (3 - (m : ℝ)) / 2 * ∫ s in (0 : ℝ)..r, s ^ m * pekarUnitChoquardRadialProfile s ^ 2 := by
  let q := pekarUnitChoquardRadialProfile
  let R := pekarUnitDilationRadialProfile
  let F : ℝ → ℝ := fun s => s ^ (m + 1) * q s ^ 2
  let A : ℝ → ℝ := fun s => s ^ m * q s * R s
  let B : ℝ → ℝ := fun s => s ^ m * q s ^ 2
  have hq := pekarUnitChoquardRadialProfile_contDiff
  have hAc : Continuous A := ((continuous_id.pow m).mul hq.continuous).mul
    pekarUnitDilationRadialProfile_contDiff.continuous
  have hBc : Continuous B := (continuous_id.pow m).mul (hq.continuous.pow 2)
  have hFc : Continuous F := (continuous_id.pow (m + 1)).mul (hq.continuous.pow 2)
  have hd (s : ℝ) : HasDerivAt F (2 * A s + ((m : ℝ) - 3) * B s) s := by
    have hqd := ((hq.differentiable (by simp)) s).hasDerivAt
    have h := ((hasDerivAt_id s).pow (m + 1)).mul (hqd.pow 2)
    convert h using 1
    · funext t
      simp only [F, q, Pi.mul_apply, Pi.pow_apply, id_eq]
    · simp only [A, B, R, q, pekarUnitDilationRadialProfile, Pi.mul_apply, Pi.pow_apply, id_eq, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_one, mul_one, pow_succ]
      ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hFc.continuousOn
    (fun s hs => hd s)
    (((hAc.const_mul 2).add (hBc.const_mul ((m : ℝ) - 3))).intervalIntegrable 0 r)
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hi
  have hsum := intervalIntegral.integral_add
    ((hAc.const_mul 2).intervalIntegrable (μ := (volume : Measure ℝ)) 0 r)
    ((hBc.const_mul ((m : ℝ) - 3)).intervalIntegrable (μ := (volume : Measure ℝ)) 0 r)
  rw [hsum, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  change (∫ s in (0 : ℝ)..r, A s) = F r / 2 +
    (3 - (m : ℝ)) / 2 * ∫ s in (0 : ℝ)..r, B s
  linarith

end Spatial.Analysis
