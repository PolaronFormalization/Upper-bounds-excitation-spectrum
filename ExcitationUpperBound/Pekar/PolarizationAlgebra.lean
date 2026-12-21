import StrongCoupling.Spatial.Basic
import Mathlib.Tactic

/-! Exact scalar algebra in the blueprint's two-point Coulomb polarization
identity. The half-space kernel and integral steps are separate obligations. -/
namespace Spatial.Analysis

lemma pekar_twoPointPolarization_identity (k₁ k₂ a a' b b' : ℝ) :
    k₁ * (a * b + a' * b') + k₂ * (a * b' + a' * b) =
      (1 / 2 : ℝ) * (k₁ + k₂) * (a + a') * (b + b') +
        (1 / 2 : ℝ) * (k₁ - k₂) * (a - a') * (b - b') := by
  ring

lemma pekar_polarization_sign_defect_nonneg (s t : ℝ) :
    0 ≤ |s| * |t| - s * t := by
  rw [← abs_mul]
  exact sub_nonneg.mpr (le_abs_self _)

lemma pekar_polarization_sign_defect_pos {s t : ℝ}
    (hs : 0 < s) (ht : t < 0) :
    0 < |s| * |t| - s * t := by
  rw [abs_of_pos hs, abs_of_neg ht]
  nlinarith [mul_neg_of_pos_of_neg hs ht]

end Spatial.Analysis
