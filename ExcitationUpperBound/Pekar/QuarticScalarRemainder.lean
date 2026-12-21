import ExcitationUpperBound.Pekar.QuarticDenominator

/-! The final scalar normalization step in the blueprint cubic remainder. -/
noncomputable section
namespace Spatial.Analysis

lemma pekar_quartic_scalar_remainder (s t q r C₀ C_Q : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hst : s ≤ t ^ 2)
    (hC₀ : 0 ≤ C₀) (hC_Q : 0 ≤ C_Q)
    (hq : |q| ≤ C_Q * t ^ 2) (hr : |r| ≤ C₀ * t ^ 3) :
    |(q + r) / (1 + s) ^ 2 - q| ≤ (C₀ + 3 * C_Q) * t ^ 3 := by
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg (1 - t)]
  have hnorm := pekar_normalization_error_abs_le s q r hs hs1
  have hqnonneg : 0 ≤ |q| := abs_nonneg q
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hsq : s * |q| ≤ t ^ 2 * (C_Q * t ^ 2) :=
    (mul_le_mul_of_nonneg_right hst hqnonneg).trans
      (mul_le_mul_of_nonneg_left hq ht2)
  have ht4 : t ^ 4 ≤ t ^ 3 := by
    nlinarith [mul_nonneg (pow_nonneg ht 3) (sub_nonneg.mpr ht1)]
  have hprod : s * |q| ≤ C_Q * t ^ 3 := by
    calc
      _ ≤ t ^ 2 * (C_Q * t ^ 2) := hsq
      _ = C_Q * t ^ 4 := by ring
      _ ≤ C_Q * t ^ 3 := mul_le_mul_of_nonneg_left ht4 hC_Q
  nlinarith [hnorm, hr, hprod]

end Spatial.Analysis
