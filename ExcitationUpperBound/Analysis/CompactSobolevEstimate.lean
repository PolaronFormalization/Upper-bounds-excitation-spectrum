import ExcitationUpperBound.Analysis.CompactSobolevSix
import Mathlib.Analysis.MeanInequalities

noncomputable section
open MeasureTheory
open scoped ENNReal Topology

namespace Real

/-- The numerical cancellation and three-variable arithmetic--geometric mean step.
All analytic inputs are the displayed, finite real inequalities. -/
lemma compact_sobolev_scalar_estimate (s d₀ d₁ d₂ A₀ A₁ A₂ : ℝ)
    (hs : 0 ≤ s) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hbase : s ^ 6 ≤ sqrt A₀ * sqrt A₁ * sqrt A₂)
    (h₀ : A₀ ≤ 4 * s ^ 3 * d₀) (h₁ : A₁ ≤ 4 * s ^ 3 * d₁)
    (h₂ : A₂ ≤ 4 * s ^ 3 * d₂) :
    s ≤ (4 / sqrt 3) * sqrt (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) := by
  by_cases hz : s = 0
  · subst s
    positivity
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hz)
  have hsquare := pow_le_pow_left₀ (pow_nonneg hs 6) hbase 2
  simp only [mul_pow, sq_sqrt hA₀, sq_sqrt hA₁, sq_sqrt hA₂] at hsquare
  have hprod₀₁ : A₀ * A₁ ≤ (4 * s ^ 3 * d₀) * (4 * s ^ 3 * d₁) :=
    mul_le_mul h₀ h₁ hA₁ (by positivity)
  have hprod := mul_le_mul hprod₀₁ h₂ hA₂ (by positivity)
  have hscaled : s ^ 9 * s ^ 3 ≤ s ^ 9 * (64 * (d₀ * d₁ * d₂)) := by
    convert hsquare.trans hprod using 1 <;> ring
  have hcubic : s ^ 3 ≤ 64 * (d₀ * d₁ * d₂) :=
    (mul_le_mul_iff_right₀ (pow_pos hspos 9)).mp hscaled
  have ham : (d₀ * d₁ * d₂) ^ 2 ≤ ((d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) / 3) ^ 3 := by
    have hmean := geom_mean_le_arith_mean3_weighted
      (w₁ := (1 / 3 : ℝ)) (w₂ := (1 / 3 : ℝ)) (w₃ := (1 / 3 : ℝ))
      (p₁ := d₀ ^ 2) (p₂ := d₁ ^ 2) (p₃ := d₂ ^ 2)
      (by norm_num) (by norm_num) (by norm_num)
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (by norm_num)
    have hmean' : (d₀ ^ 2) ^ (1 / 3 : ℝ) * (d₁ ^ 2) ^ (1 / 3 : ℝ) *
        (d₂ ^ 2) ^ (1 / 3 : ℝ) ≤ (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) / 3 := by
      convert hmean using 1 <;> ring
    have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤
      (d₀ ^ 2) ^ (1 / 3 : ℝ) * (d₁ ^ 2) ^ (1 / 3 : ℝ) * (d₂ ^ 2) ^ (1 / 3 : ℝ)) hmean' 3
    have hr (a : ℝ) (ha : 0 ≤ a) : (a ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = a := by
      simpa only [one_div, Nat.cast_ofNat] using
        rpow_inv_natCast_pow ha (by norm_num : (3 : ℕ) ≠ 0)
    have hr₀ := hr (d₀ ^ 2) (sq_nonneg _)
    have hr₁ := hr (d₁ ^ 2) (sq_nonneg _)
    have hr₂ := hr (d₂ ^ 2) (sq_nonneg _)
    simp only [mul_pow, hr₀, hr₁, hr₂] at hp
    convert hp using 1 <;> ring
  have hsix : s ^ 6 ≤ 4096 * ((d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) / 3) ^ 3 := by
    have hsq := pow_le_pow_left₀ (pow_nonneg hs 3) hcubic 2
    have hb := mul_le_mul_of_nonneg_left ham (by norm_num : (0 : ℝ) ≤ 4096)
    calc
      s ^ 6 ≤ 4096 * (d₀ * d₁ * d₂) ^ 2 := by convert hsq using 1 <;> ring
      _ ≤ _ := hb
  have hG : 0 ≤ (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) / 3 := by positivity
  have he : (4 * sqrt ((d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) / 3)) ^ 6 =
      4096 * ((d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) / 3) ^ 3 := by
    simp only [mul_pow, show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_sqrt hG]
    norm_num
  have hroot : s ≤ 4 * sqrt ((d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) / 3) :=
    (pow_le_pow_iff_left₀ hs (by positivity) (by norm_num : (6 : ℕ) ≠ 0)).mp (by rwa [he])
  convert hroot using 1
  rw [sqrt_div (by positivity : (0 : ℝ) ≤ d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) 3]
  ring

end Real

namespace Spatial.Analysis

def compactSobolevMoment (φ : CompactSchwartzTest) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ‖φ.val x‖ₑ ^ n

lemma compactSobolevMoment_ne_top (φ : CompactSchwartzTest) (n : ℕ) (hn : n ≠ 0) :
    compactSobolevMoment φ n ≠ ⊤ := by
  have hp : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp (ENNReal.natCast_ne_top n)
    (φ.val.memLp (n : ℝ≥0∞) volume).eLpNorm_lt_top
  simpa only [ENNReal.toReal_natCast, ENNReal.rpow_natCast, compactSobolevMoment] using h.ne

/-- The actual canonical `Lp` class has exactly the stated finite moment as its norm power. -/
lemma compactSobolevMoment_norm_pow (φ : CompactSchwartzTest) (n : ℕ)
    [Fact (1 ≤ (n : ℝ≥0∞))] (hn : n ≠ 0) :
    ‖CompactSchwartzTest.toLp (n : ℝ≥0∞) φ‖ ^ n = (compactSobolevMoment φ n).toReal := by
  have hp : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  rw [Lp.norm_def, eLpNorm_congr_ae (CompactSchwartzTest.toLp_ae (n : ℝ≥0∞) φ),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp (ENNReal.natCast_ne_top n)
      (φ.val.memLp (n : ℝ≥0∞) volume).aestronglyMeasurable]
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast, ← ENNReal.toReal_rpow]
  simpa only [one_div, compactSobolevMoment] using
    Real.rpow_inv_natCast_pow (ENNReal.toReal_nonneg :
      0 ≤ (∫⁻ x, ‖φ.val x‖ₑ ^ n ∂volume).toReal) hn

private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The exact source constant, on actual canonical compact tests and their actual `Lp` classes. -/
theorem compactSobolev_six_estimate (φ : CompactSchwartzTest) :
    ‖CompactSchwartzTest.toLp 6 φ‖ ≤ (4 / Real.sqrt 3) *
      Real.sqrt (∑ j : Fin 3, ‖CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)‖ ^ 2) := by
  let s := ‖CompactSchwartzTest.toLp 6 φ‖
  let d (j : Fin 3) := ‖CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)‖
  let A (j : Fin 3) :=
    (∫⁻ x, compactSobolevDerivativeNorm (compactSobolevFourthPower φ) j x).toReal
  letI : Fact (1 ≤ ((6 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ ((2 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
  have h6 := compactSobolevMoment_ne_top φ 6 (by norm_num)
  have h2 (j : Fin 3) := compactSobolevMoment_ne_top
    (CompactSchwartzTest.coordinateDerivative j φ) 2 (by norm_num)
  have hA (j : Fin 3) :
      (∫⁻ x, compactSobolevDerivativeNorm (compactSobolevFourthPower φ) j x) ≠ ⊤ := by
    simpa only [compactSobolevMoment, pow_one, compactSobolevDerivativeNorm] using
      compactSobolevMoment_ne_top
        (CompactSchwartzTest.coordinateDerivative j (compactSobolevFourthPower φ)) 1 (by norm_num)
  have hm6 : s ^ 6 = (compactSobolevMoment φ 6).toReal :=
    compactSobolevMoment_norm_pow φ 6 (by norm_num)
  have hm2 (j : Fin 3) : d j ^ 2 =
      (compactSobolevMoment (CompactSchwartzTest.coordinateDerivative j φ) 2).toReal :=
    compactSobolevMoment_norm_pow _ 2 (by norm_num)
  have hsqrt6 : Real.sqrt (compactSobolevMoment φ 6).toReal = s ^ 3 := by
    rw [← hm6, show s ^ 6 = (s ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hsqrt2 (j : Fin 3) : Real.sqrt
      (compactSobolevMoment (CompactSchwartzTest.coordinateDerivative j φ) 2).toReal = d j := by
    rw [← hm2, Real.sqrt_sq (norm_nonneg _)]
  have hbound (j : Fin 3) : A j ≤ 4 * s ^ 3 * d j := by
    have hfinite : (4 * (compactSobolevMoment φ 6) ^ (1 / 2 : ℝ) *
        (compactSobolevMoment (CompactSchwartzTest.coordinateDerivative j φ) 2) ^ (1 / 2 : ℝ)) ≠ ⊤ := by
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h6))
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (h2 j))
    have h := ENNReal.toReal_mono hfinite (compactSobolevFourthPower_derivative_integral_le φ j)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow,
      ← Real.sqrt_eq_rpow] at h
    change A j ≤ 4 * Real.sqrt (compactSobolevMoment φ 6).toReal *
      Real.sqrt (compactSobolevMoment (CompactSchwartzTest.coordinateDerivative j φ) 2).toReal at h
    rw [hsqrt6, hsqrt2] at h
    exact h
  have hbase : s ^ 6 ≤ Real.sqrt (A 0) * Real.sqrt (A 1) * Real.sqrt (A 2) := by
    have hfinite : ((∫⁻ x, compactSobolevDerivativeNorm (compactSobolevFourthPower φ) 0 x) ^ (1 / 2 : ℝ) *
      (∫⁻ x, compactSobolevDerivativeNorm (compactSobolevFourthPower φ) 1 x) ^ (1 / 2 : ℝ) *
      (∫⁻ x, compactSobolevDerivativeNorm (compactSobolevFourthPower φ) 2 x) ^ (1 / 2 : ℝ)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hA 0))
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hA 1)))
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hA 2))
    have h := ENNReal.toReal_mono hfinite (compactSobolev_sixth_integral_le_fourth_derivatives φ)
    simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at h
    change (compactSobolevMoment φ 6).toReal ≤ Real.sqrt (A 0) * Real.sqrt (A 1) * Real.sqrt (A 2) at h
    rw [← hm6] at h
    exact h
  have h := Real.compact_sobolev_scalar_estimate s (d 0) (d 1) (d 2) (A 0) (A 1) (A 2)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hbase (hbound 0) (hbound 1) (hbound 2)
  simpa only [Fin.sum_univ_three] using h

end Spatial.Analysis
