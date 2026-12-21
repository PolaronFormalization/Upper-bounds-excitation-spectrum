import ExcitationUpperBound.Pekar.QuarticCoefficientBounds

/-! The exact normalization error used in the prescribed cubic remainder. -/
noncomputable section
namespace Spatial.Analysis

lemma pekar_normalization_error_identity (s q r : ℝ) (hs : 0 ≤ s) :
    (q + r) / (1 + s) ^ 2 - q =
      (r - q * (2 * s + s ^ 2)) / (1 + s) ^ 2 := by
  have hd : 1 + s ≠ 0 := by positivity
  field_simp [hd]
  ring

lemma pekar_normalization_factor_error_le (s : ℝ) (hs : 0 ≤ s) (hsmall : s ≤ 1) :
    (2 * s + s ^ 2) / (1 + s) ^ 2 ≤ 3 * s := by
  have hd : 0 < (1 + s) ^ 2 := by positivity
  apply (div_le_iff₀ hd).mpr
  nlinarith [sq_nonneg s, mul_nonneg hs (sub_nonneg.mpr hsmall)]

lemma pekar_normalization_error_abs_le (s q r : ℝ)
    (hs : 0 ≤ s) (hsmall : s ≤ 1) :
    |(q + r) / (1 + s) ^ 2 - q| ≤ |r| + 3 * s * |q| := by
  rw [pekar_normalization_error_identity s q r hs, abs_div]
  have hdpos : 0 < (1 + s) ^ 2 := by positivity
  rw [abs_of_pos hdpos]
  have hdone : 1 ≤ (1 + s) ^ 2 := by nlinarith [sq_nonneg s]
  have hkpos : 0 ≤ 2 * s + s ^ 2 := by positivity
  have hkle : 2 * s + s ^ 2 ≤ 3 * s := by
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hsmall)]
  have hdiv : |r - q * (2 * s + s ^ 2)| / (1 + s) ^ 2 ≤
      |r - q * (2 * s + s ^ 2)| := by
    apply (div_le_iff₀ hdpos).mpr
    exact le_mul_of_one_le_right (abs_nonneg _) hdone
  calc
    _ ≤ |r - q * (2 * s + s ^ 2)| := hdiv
    _ ≤ |r| + |q * (2 * s + s ^ 2)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        (abs_add_le r (-(q * (2 * s + s ^ 2))))
    _ = |r| + |q| * (2 * s + s ^ 2) := by rw [abs_mul, abs_of_nonneg hkpos]
    _ ≤ |r| + |q| * (3 * s) := add_le_add_right
      (mul_le_mul_of_nonneg_left hkle (abs_nonneg q)) |r|
    _ = _ := by ring

end Spatial.Analysis
