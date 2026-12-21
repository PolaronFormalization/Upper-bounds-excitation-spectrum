import ExcitationUpperBound.Analysis.Radial.RadialVolterraInitialUniqueness

/-! Prefix agreement removes the old portion of the actual Volterra integral.
The resulting short-interval estimate is the finite-radius continuation
contraction, using only the source kernel and its proved nonlinear bound. -/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Spatial.Analysis

lemma radialVolterraPotential_congr_prefix (p q : ℝ → ℝ) {a r : ℝ}
    (ha : 0 ≤ a) (hr : r ∈ Icc 0 a) (he : EqOn p q (Icc 0 a)) :
    radialVolterraPotential p r = radialVolterraPotential q r := by
  unfold radialVolterraPotential
  apply congrArg (fun z : ℝ => 4 * Real.pi * z)
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hr.1] at hs
  change radialVolterraKernel r s * p s ^ 2 = radialVolterraKernel r s * q s ^ 2
  rw [he ⟨hs.1, hs.2.trans hr.2⟩]

lemma radialVolterraNonlinearity_congr_prefix (p q : ℝ → ℝ) {a r : ℝ}
    (ha : 0 ≤ a) (hr : r ∈ Icc 0 a) (he : EqOn p q (Icc 0 a)) :
    radialVolterraNonlinearity p r = radialVolterraNonlinearity q r := by
  unfold radialVolterraNonlinearity
  rw [radialVolterraPotential_congr_prefix p q ha hr he, he hr]

lemma abs_radialVolterraIntegral_sub_le_of_prefix (p q : ℝ → ℝ)
    (hp : Continuous p) (hq : Continuous q) {R a r B D : ℝ}
    (hR : 0 ≤ R) (ha : 0 ≤ a) (har : a ≤ r) (hrR : r ≤ R)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ s ∈ Icc 0 R, |p s| ≤ B ∧ |q s| ≤ B)
    (hd : ∀ s ∈ Icc 0 R, |p s - q s| ≤ D)
    (he : EqOn p q (Icc 0 a)) :
    |radialVolterraIntegral p r - radialVolterraIntegral q r| ≤
      R * (1 + 2 * Real.pi * R ^ 2 * B ^ 2) * D * (r - a) := by
  have hr0 := ha.trans har
  by_cases hrz : r = 0
  · subst r
    have haz : a = 0 := le_antisymm har ha
    subst a
    simp [radialVolterraIntegral]
  have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
  let L : ℝ := 1 + 2 * Real.pi * R ^ 2 * B ^ 2
  let F : ℝ → ℝ := fun s => radialVolterraKernel r s *
    (radialVolterraNonlinearity p s - radialVolterraNonlinearity q s)
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  have hNc : ContinuousOn
      (fun s => radialVolterraNonlinearity p s - radialVolterraNonlinearity q s) (Ici 0) :=
    (radialVolterraNonlinearity_continuousOn p hp).sub
      (radialVolterraNonlinearity_continuousOn q hq)
  have hFi (l u : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) : IntervalIntegrable F volume l u := by
    apply ContinuousOn.intervalIntegrable_of_Icc hlu
    exact hk.continuousOn.mul (hNc.mono (fun s hs => hl.trans hs.1))
  have hPi : IntervalIntegrable
      (fun s : ℝ => radialVolterraKernel r s * radialVolterraNonlinearity p s) volume 0 r := by
    apply ContinuousOn.intervalIntegrable_of_Icc hr0
    exact hk.continuousOn.mul ((radialVolterraNonlinearity_continuousOn p hp).mono
      (fun s hs => hs.1))
  have hQi : IntervalIntegrable
      (fun s : ℝ => radialVolterraKernel r s * radialVolterraNonlinearity q s) volume 0 r := by
    apply ContinuousOn.intervalIntegrable_of_Icc hr0
    exact hk.continuousOn.mul ((radialVolterraNonlinearity_continuousOn q hq).mono
      (fun s hs => hs.1))
  have hdiff : radialVolterraIntegral p r - radialVolterraIntegral q r = ∫ s in (0 : ℝ)..r, F s := by
    unfold radialVolterraIntegral
    rw [← intervalIntegral.integral_sub hPi hQi]
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only [F]
    ring
  have hzero : (∫ s in (0 : ℝ)..a, F s) = 0 := by
    calc
      _ = ∫ s in (0 : ℝ)..a, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ha] at hs
        dsimp only [F]
        rw [radialVolterraNonlinearity_congr_prefix p q ha hs he, sub_self, mul_zero]
      _ = 0 := by simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hFi 0 a le_rfl ha) (hFi a r ha har)
  rw [hzero, zero_add] at hsplit
  have hnorm : ‖∫ s in a..r, F s‖ ≤ R * L * D * |r - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [uIoc_of_le har] at hs
    have hs0 : 0 ≤ s := ha.trans hs.1.le
    have hsk := radialVolterraKernel_nonneg hrp ⟨hs0, hs.2⟩
    have hkR : radialVolterraKernel r s ≤ R := by
      calc
        _ ≤ s := by
          unfold radialVolterraKernel
          calc
            s * (1 - s / r) ≤ s * 1 := mul_le_mul_of_nonneg_left
              (sub_le_self 1 (div_nonneg hs0 hr0)) hs0
            _ = s := mul_one _
        _ ≤ R := hs.2.trans hrR
    have hN := abs_radialVolterraNonlinearity_sub_le p q hp hq hR hB hD hb hd
      (show s ∈ Icc 0 R from ⟨hs0, hs.2.trans hrR⟩)
    change |radialVolterraKernel r s *
      (radialVolterraNonlinearity p s - radialVolterraNonlinearity q s)| ≤ R * L * D
    rw [abs_mul, abs_of_nonneg hsk]
    calc
      _ ≤ R * (L * D) := mul_le_mul hkR hN (abs_nonneg _) hR
      _ = _ := by ring
  rw [hdiff, ← hsplit, ← Real.norm_eq_abs]
  simpa only [abs_of_nonneg (sub_nonneg.mpr har), L] using hnorm

end Spatial.Analysis
