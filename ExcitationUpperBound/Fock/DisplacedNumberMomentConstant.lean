import ExcitationUpperBound.Fock.Weyl.WeylCutoffSecondMoment

noncomputable section
namespace Spatial.Bosons

def displacedNumberMomentConstant (C₀ : ℝ) (b : Spatial.Bosons.OneBoson) : ℝ :=
  C₀ + 1 + 2 * ‖b‖ * Real.sqrt (C₀ + 1) + ‖b‖ ^ 2

theorem displacedNumberMomentConstant_bound (C₀ α : ℝ) (hC : 0 < C₀)
    (ha : 1 ≤ α) (b : Spatial.Bosons.OneBoson) (N : ℕ) (hN : (N : ℝ) ≤ C₀ * α ^ 2) :
    (α⁻¹ * (Real.sqrt (N + 1 : ℕ) + ‖-((α : ℂ) • b)‖)) ^ 2 ≤
      displacedNumberMomentConstant C₀ b := by
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hi : 0 ≤ α⁻¹ := inv_nonneg.mpr hp.le
  have hi1 : α⁻¹ ≤ 1 := (inv_le_one₀ hp).mpr ha
  have hi2 : α⁻¹ ^ 2 ≤ 1 := by nlinarith
  have hc : 0 ≤ C₀ + 1 := by linarith
  have hn : α⁻¹ ^ 2 * (N : ℝ) ≤ C₀ := by
    have h := mul_le_mul_of_nonneg_left hN (sq_nonneg α⁻¹)
    have he : α⁻¹ ^ 2 * (C₀ * α ^ 2) = C₀ := by field_simp; <;> ring
    exact h.trans_eq he
  have hn1 : α⁻¹ ^ 2 * ((N + 1 : ℕ) : ℝ) ≤ C₀ + 1 := by
    push_cast
    nlinarith
  have hs : α⁻¹ * Real.sqrt (N + 1 : ℕ) ≤ Real.sqrt (C₀ + 1) := by
    have hsq : (α⁻¹ * Real.sqrt (N + 1 : ℕ)) ^ 2 ≤
        (Real.sqrt (C₀ + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hc]
      exact hn1
    nlinarith [Real.sqrt_nonneg (C₀ + 1),
      mul_nonneg hi (Real.sqrt_nonneg ((N + 1 : ℕ) : ℝ))]
  have hf : ‖-((α : ℂ) • b)‖ = α * ‖b‖ := by
    rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hp.le]
  have he : α⁻¹ * (Real.sqrt (N + 1 : ℕ) + ‖-((α : ℂ) • b)‖) =
      α⁻¹ * Real.sqrt (N + 1 : ℕ) + ‖b‖ := by
    rw [hf, mul_add, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
  rw [he]
  have hsum : (α⁻¹ * Real.sqrt (N + 1 : ℕ) + ‖b‖) ^ 2 ≤
      (Real.sqrt (C₀ + 1) + ‖b‖) ^ 2 := by
    nlinarith [norm_nonneg b, Real.sqrt_nonneg (C₀ + 1),
      mul_nonneg hi (Real.sqrt_nonneg ((N + 1 : ℕ) : ℝ))]
  have heq : (Real.sqrt (C₀ + 1) + ‖b‖) ^ 2 = displacedNumberMomentConstant C₀ b := by
    unfold displacedNumberMomentConstant
    nlinarith [Real.sq_sqrt hc]
  exact hsum.trans_eq heq

end Spatial.Bosons
