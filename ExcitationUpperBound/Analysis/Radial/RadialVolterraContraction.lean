import ExcitationUpperBound.Analysis.Radial.RadialVolterraNonlinearity

/-! The actual Volterra integral has the blueprint contraction constant
R²(1+2πR²B²)/6. This unit proves equal-initial-value uniqueness on a
finite interval where that constant is less than one. -/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Spatial.Analysis

def radialVolterraIntegral (q : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * radialVolterraNonlinearity q s

private lemma volterra_integrand_intervalIntegrable (q : ℝ → ℝ) (hq : Continuous q)
    {r : ℝ} (hr : 0 ≤ r) :
    IntervalIntegrable
      (fun s : ℝ => radialVolterraKernel r s * radialVolterraNonlinearity q s) volume 0 r := by
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  apply ContinuousOn.intervalIntegrable_of_Icc hr
  exact hk.continuousOn.mul ((radialVolterraNonlinearity_continuousOn q hq).mono
    (fun s hs => hs.1))

lemma abs_radialVolterraIntegral_sub_le (p q : ℝ → ℝ)
    (hp : Continuous p) (hq : Continuous q) {R B D : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ s ∈ Icc 0 R, |p s| ≤ B ∧ |q s| ≤ B)
    (hd : ∀ s ∈ Icc 0 R, |p s - q s| ≤ D)
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    |radialVolterraIntegral p r - radialVolterraIntegral q r| ≤
      (R ^ 2 / 6 * (1 + 2 * Real.pi * R ^ 2 * B ^ 2)) * D := by
  by_cases hr0 : r = 0
  · subst r
    simp only [radialVolterraIntegral, intervalIntegral.integral_same, sub_self, abs_zero]
    positivity
  have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
  let L : ℝ := 1 + 2 * Real.pi * R ^ 2 * B ^ 2
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hNp := volterra_integrand_intervalIntegrable p hp hr.1
  have hNq := volterra_integrand_intervalIntegrable q hq hr.1
  have he : radialVolterraIntegral p r - radialVolterraIntegral q r =
      ∫ s in (0 : ℝ)..r, radialVolterraKernel r s *
        (radialVolterraNonlinearity p s - radialVolterraNonlinearity q s) := by
    unfold radialVolterraIntegral
    rw [← intervalIntegral.integral_sub hNp hNq]
    apply intervalIntegral.integral_congr
    intro s hs
    ring
  have hN : IntervalIntegrable (fun s : ℝ => radialVolterraKernel r s *
      (radialVolterraNonlinearity p s - radialVolterraNonlinearity q s)) volume 0 r := by
    have hh := hNp.sub hNq
    convert hh using 1
    funext s
    ring
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  have hu : IntervalIntegrable (fun s : ℝ => radialVolterraKernel r s * (L * D)) volume 0 r :=
    (hk.mul continuous_const).intervalIntegrable 0 r
  have hm : (∫ s in (0 : ℝ)..r, |radialVolterraKernel r s *
      (radialVolterraNonlinearity p s - radialVolterraNonlinearity q s)|) ≤
      ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * (L * D) := by
    apply intervalIntegral.integral_mono_on hr.1 hN.abs hu
    intro s hs
    rw [abs_mul, abs_of_nonneg (radialVolterraKernel_nonneg hrp hs)]
    apply mul_le_mul_of_nonneg_left _ (radialVolterraKernel_nonneg hrp hs)
    exact abs_radialVolterraNonlinearity_sub_le p q hp hq hR hB hD hb hd
      ⟨hs.1, hs.2.trans hr.2⟩
  rw [he]
  calc
    _ ≤ ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * (L * D) :=
      (intervalIntegral.abs_integral_le_integral_abs (μ := (volume : Measure ℝ)) hr.1).trans hm
    _ = r ^ 2 / 6 * (L * D) := by
      rw [intervalIntegral.integral_mul_const, integral_radialVolterraKernel hr.1]
    _ ≤ R ^ 2 / 6 * (L * D) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right ((sq_le_sq₀ hr.1 hR).mpr hr.2) (by norm_num))
        (mul_nonneg hL hD)
    _ = _ := by dsimp only [L]; ring

/-- Equal initial values and the exact Volterra equation force equality on
any bounded interval satisfying the explicitly proved contraction bound. -/
theorem radialVolterra_eqOn_of_contraction (p q : ℝ → ℝ)
    (hp : Continuous p) (hq : Continuous q) {R B : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hb : ∀ s ∈ Icc 0 R, |p s| ≤ B ∧ |q s| ≤ B)
    (hc : R ^ 2 / 6 * (1 + 2 * Real.pi * R ^ 2 * B ^ 2) < 1)
    (hzero : p 0 = q 0)
    (hpe : ∀ r ∈ Icc 0 R, p r = p 0 + radialVolterraIntegral p r)
    (hqe : ∀ r ∈ Icc 0 R, q r = q 0 + radialVolterraIntegral q r) :
    EqOn p q (Icc 0 R) := by
  obtain ⟨t, ht, hmax⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) R)).exists_isMaxOn
    ⟨0, by simp [hR]⟩ (hp.sub hq).abs.continuousOn
  let D : ℝ := |p t - q t|
  have hD : 0 ≤ D := abs_nonneg _
  have hd : ∀ s ∈ Icc 0 R, |p s - q s| ≤ D := fun s hs => hmax hs
  have hi := abs_radialVolterraIntegral_sub_le p q hp hq hR hB hD hb hd ht
  have he : p t - q t = radialVolterraIntegral p t - radialVolterraIntegral q t := by
    rw [hpe t ht, hqe t ht, hzero]
    ring
  have hDb : D ≤ (R ^ 2 / 6 * (1 + 2 * Real.pi * R ^ 2 * B ^ 2)) * D := by
    calc
      D = |radialVolterraIntegral p t - radialVolterraIntegral q t| := congrArg abs he
      _ ≤ _ := hi
  have hDz : D = 0 := by nlinarith
  intro s hs
  have hh : |p s - q s| = 0 := le_antisymm ((hd s hs).trans_eq hDz) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hh)

end Spatial.Analysis
