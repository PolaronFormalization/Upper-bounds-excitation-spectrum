module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Norm and dimension bounds for a trial map

These are the linear-algebra deductions in Sections 5.7 and 7.3 of the
parabolic min–max blueprint. The source and target use their actual Hilbert
space norms. In the application, the source is the finite-dimensional
effective trial subspace with its inherited norm.

The analytic Gram estimate is an explicit hypothesis of these helper lemmas.
It must be proved for the physical trial map before applying them.
-/

public section

namespace Spatial

open scoped InnerProductSpace

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A polarized estimate on unit source vectors extends to all source vectors
with the product of their norms. Zero vectors are handled separately. -/
theorem trialMap_gram_bound_of_unit_bound
    (S : E →ₗ[ℂ] F) (c δ : ℝ)
    (hunit : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 →
      ‖⟪S x, S y⟫_ℂ - (c : ℂ) * ⟪x, y⟫_ℂ‖ ≤ δ) :
    ∀ x y : E,
      ‖⟪S x, S y⟫_ℂ - (c : ℂ) * ⟪x, y⟫_ℂ‖ ≤ δ * ‖x‖ * ‖y‖ := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  let ux : E := (‖x‖⁻¹ : ℂ) • x
  let uy : E := (‖y‖⁻¹ : ℂ) • y
  have hux : ‖ux‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hx
  have huy : ‖uy‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hy
  have hnx : (‖x‖ : ℂ) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  have hny : (‖y‖ : ℂ) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
  have hrestore_x : (‖x‖ : ℂ) • ux = x := by simp [ux, smul_smul, hnx]
  have hrestore_y : (‖y‖ : ℂ) • uy = y := by simp [uy, smul_smul, hny]
  have hfactor :
      ⟪S x, S y⟫_ℂ - (c : ℂ) * ⟪x, y⟫_ℂ =
        (‖x‖ : ℂ) * (‖y‖ : ℂ) *
          (⟪S ux, S uy⟫_ℂ - (c : ℂ) * ⟪ux, uy⟫_ℂ) := by
    calc
      _ = ⟪S ((‖x‖ : ℂ) • ux), S ((‖y‖ : ℂ) • uy)⟫_ℂ -
          (c : ℂ) * ⟪(‖x‖ : ℂ) • ux, (‖y‖ : ℂ) • uy⟫_ℂ := by
            rw [hrestore_x, hrestore_y]
      _ = _ := by
        simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        ring
  rw [hfactor]
  simp only [norm_mul, Complex.norm_real, norm_norm]
  calc
    _ ≤ ‖x‖ * ‖y‖ * δ :=
      mul_le_mul_of_nonneg_left (hunit ux uy hux huy) (mul_nonneg (norm_nonneg x) (norm_nonneg y))
    _ = δ * ‖x‖ * ‖y‖ := by ring

/-- The diagonal of a polarized Gram estimate controls the squared norm. -/
theorem trialMap_norm_sq_error_le
    (S : E →ₗ[ℂ] F) (c δ : ℝ)
    (hgram : ∀ x y : E,
      ‖⟪S x, S y⟫_ℂ - (c : ℂ) * ⟪x, y⟫_ℂ‖ ≤ δ * ‖x‖ * ‖y‖)
    (x : E) :
    |‖S x‖ ^ 2 - c * ‖x‖ ^ 2| ≤ δ * ‖x‖ ^ 2 := by
  have hdiag := hgram x x
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hdiag
  simpa only [pow_two, mul_assoc] using hdiag

/-- Both norm bounds follow from the same Gram estimate; no sign assumption
on the central coefficient is needed for this algebraic deduction. -/
theorem trialMap_norm_sq_bounds
    (S : E →ₗ[ℂ] F) (c δ : ℝ)
    (hgram : ∀ x y : E,
      ‖⟪S x, S y⟫_ℂ - (c : ℂ) * ⟪x, y⟫_ℂ‖ ≤ δ * ‖x‖ * ‖y‖)
    (x : E) :
    (c - δ) * ‖x‖ ^ 2 ≤ ‖S x‖ ^ 2 ∧
      ‖S x‖ ^ 2 ≤ (c + δ) * ‖x‖ ^ 2 := by
  obtain ⟨hlower, hupper⟩ := abs_le.mp (trialMap_norm_sq_error_le S c δ hgram x)
  constructor <;> nlinarith only [hlower, hupper]

/-- If the error coefficient is at most half the central coefficient, the
trial norm lies between one half and three halves of the reference norm. -/
theorem trialMap_norm_sq_bounds_of_error_le_half
    (S : E →ₗ[ℂ] F) (c δ : ℝ)
    (hgram : ∀ x y : E,
      ‖⟪S x, S y⟫_ℂ - (c : ℂ) * ⟪x, y⟫_ℂ‖ ≤ δ * ‖x‖ * ‖y‖)
    (herror : δ ≤ c / 2) (x : E) :
    (c / 2) * ‖x‖ ^ 2 ≤ ‖S x‖ ^ 2 ∧
      ‖S x‖ ^ 2 ≤ (3 * c / 2) * ‖x‖ ^ 2 := by
  obtain ⟨hlower, hupper⟩ := trialMap_norm_sq_bounds S c δ hgram x
  have herror_mul := mul_le_mul_of_nonneg_right herror (sq_nonneg ‖x‖)
  constructor <;> nlinarith only [hlower, hupper, herror_mul]

/-- A strictly positive lower norm bound makes a linear trial map injective. -/
theorem trialMap_injective_of_norm_sq_lower_bound
    (S : E →ₗ[ℂ] F) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ x : E, c * ‖x‖ ^ 2 ≤ ‖S x‖ ^ 2) :
    Function.Injective S := by
  intro x y hxy
  have hzero : S (x - y) = 0 := by simp only [map_sub, hxy, sub_self]
  by_contra hne
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hpositive : 0 < c * ‖x - y‖ ^ 2 := mul_pos hc (pow_pos hnorm 2)
  have hnonpositive : c * ‖x - y‖ ^ 2 ≤ 0 := by
    simpa [hzero] using hlower (x - y)
  exact (not_lt_of_ge hnonpositive) hpositive

/-- A Gram error strictly smaller than the central coefficient implies
injectivity on the entire source space, including all complex combinations. -/
theorem trialMap_injective_of_gram_bound
    (S : E →ₗ[ℂ] F) (c δ : ℝ)
    (hgram : ∀ x y : E,
      ‖⟪S x, S y⟫_ℂ - (c : ℂ) * ⟪x, y⟫_ℂ‖ ≤ δ * ‖x‖ * ‖y‖)
    (herror : δ < c) :
    Function.Injective S := by
  apply trialMap_injective_of_norm_sq_lower_bound S (sub_pos.mpr herror)
  intro x
  exact (trialMap_norm_sq_bounds S c δ hgram x).1

/-- The actual range of a trial map has the source finrank when the Gram
lower bound is positive. This applies in particular to a finite trial space. -/
theorem trialMap_finrank_range_of_gram_bound
    (S : E →ₗ[ℂ] F) (c δ : ℝ)
    (hgram : ∀ x y : E,
      ‖⟪S x, S y⟫_ℂ - (c : ℂ) * ⟪x, y⟫_ℂ‖ ≤ δ * ‖x‖ * ‖y‖)
    (herror : δ < c) :
    Module.finrank ℂ (LinearMap.range S) = Module.finrank ℂ E := by
  exact LinearMap.finrank_range_of_inj (trialMap_injective_of_gram_bound S c δ hgram herror)

end Spatial
