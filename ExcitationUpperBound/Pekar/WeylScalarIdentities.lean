import ExcitationUpperBound.Pekar.Field.ChosenField
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

private theorem real_complex_inner (x y : Spatial.OnePhonon) :
    inner ℝ x y = (inner ℂ x y).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (inner ℂ x y).re + ‖y‖ ^ 2 at hc
  linarith

theorem weylDisplacement_scaled_norm (α : ℝ) (ha : α ≠ 0) (φ : Spatial.OnePhonon) :
    α⁻¹ ^ 2 * ‖(α : ℂ) • φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]

theorem weylDisplacement_scaled_pairing (α : ℝ) (ha : α ≠ 0) (φ ρ : Spatial.OnePhonon) :
    (((α⁻¹ : ℝ) : ℂ) * inner ℂ ρ ((α : ℂ) • φ)).re = inner ℝ φ ρ := by
  rw [inner_smul_right, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ha,
    Complex.ofReal_one, one_mul, real_complex_inner]
  exact inner_re_symm (𝕜 := ℂ) ρ φ

/-- Scalar bookkeeping of the source completion; no analytic hypothesis. -/
theorem pekarWeylCompletion_scalar (q k n m s a p e t f : ℝ)
    (hq : q = k + t * n - 2 * s + t * (2 * a + f * m) - 2 * p)
    (hf : t * f = -2 * e) :
    q - e * m = (k - 3 * e * m - 2 * p) + t * n + (-2 * s + 2 * t * a) := by
  have hm := congrArg (fun x : ℝ => x * m) hf
  nlinarith only [hq, hm]

end Spatial.Analysis
