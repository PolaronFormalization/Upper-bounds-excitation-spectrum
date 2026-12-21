module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Algebra of the momentum dressing

These finite-sum and sesquilinear identities are the algebraic part of
Section 4.1 of the parabolic min–max blueprint. The analytic inputs to the
momentum pairing are stated explicitly: the two diagonal derivative
pairings vanish, and the mixed derivative pairings satisfy integration by
parts. The physical Pekar field must supply those inputs separately.
-/

public section

namespace Spatial

open scoped InnerProductSpace BigOperators

section RealGram

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pairing a derivative combination against one derivative extracts the
corresponding momentum component when the derivative Gram matrix is scalar. -/
theorem inner_sum_smul_of_diagonal_gram
    (d : ι → E) (G : ℝ)
    (hgram : ∀ i j, ⟪d i, d j⟫_ℝ = if i = j then G else 0)
    (P : ι → ℝ) (j : ι) :
    ⟪∑ i, P i • d i, d j⟫_ℝ = G * P j := by
  simp only [sum_inner, real_inner_smul_left, hgram]
  simp [mul_comm]

/-- The squared norm of the derivative combination is the scalar Gram
constant times the Euclidean squared norm of its coefficients. -/
theorem norm_sq_sum_smul_of_diagonal_gram
    (d : ι → E) (G : ℝ)
    (hgram : ∀ i j, ⟪d i, d j⟫_ℝ = if i = j then G else 0)
    (P : EuclideanSpace ℝ ι) :
    ‖∑ i, P i • d i‖ ^ 2 = G * ‖P‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sum]
  simp only [real_inner_smul_right,
    inner_sum_smul_of_diagonal_gram d G hgram]
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The correction used in the momentum dressing has exactly the parabolic
normalization when the effective mass is twice the derivative Gram constant. -/
theorem scaled_derivative_combination_norm_sq
    (d : ι → E) (G α : ℝ)
    (hgram : ∀ i j, ⟪d i, d j⟫_ℝ = if i = j then G else 0)
    (hG : G ≠ 0) (hα : α ≠ 0) (P : EuclideanSpace ℝ ι) :
    ‖(α ^ 2 * (2 * G))⁻¹ • (∑ i, P i • d i)‖ ^ 2 =
      ‖P‖ ^ 2 / (2 * α ^ 4 * (2 * G)) := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    norm_sq_sum_smul_of_diagonal_gram d G hgram P]
  field_simp

end RealGram

section ComplexDressing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A real inner product makes the real and imaginary parts orthogonal in
the underlying real Hilbert space. -/
theorem norm_sq_negative_imaginary_shift
    (φ η : E) (hreal : (⟪φ, η⟫_ℂ).im = 0) :
    ‖φ - Complex.I • η‖ ^ 2 = ‖φ‖ ^ 2 + ‖η‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_smul, inner_smul_right]
  change ‖φ‖ ^ 2 - 2 * (Complex.I * ⟪φ, η⟫_ℂ).re +
    (‖Complex.I‖ * ‖η‖) ^ 2 = _
  simp [Complex.mul_re, hreal]

/-- With scalar product conjugate-linear in the first variable and momentum
`-i ∂`, the negative imaginary shift gives the positive mixed pairing.
The hypotheses are precisely the integration-by-parts identities required
of the physical field and its momentum correction. -/
theorem inner_momentum_of_negative_imaginary_shift
    (φ η dφ dη : E) (α : ℝ)
    (hφ : ⟪φ, dφ⟫_ℂ = 0)
    (hη : ⟪η, dη⟫_ℂ = 0)
    (hparts : ⟪φ, dη⟫_ℂ = -⟪η, dφ⟫_ℂ) :
    ⟪(α : ℂ) • (φ - Complex.I • η),
      (-Complex.I) • ((α : ℂ) • (dφ - Complex.I • dη))⟫_ℂ =
      2 * (α : ℂ) ^ 2 * ⟪η, dφ⟫_ℂ := by
  simp only [inner_smul_left, inner_smul_right, inner_sub_left,
    inner_sub_right, Complex.conj_ofReal, Complex.conj_I, hφ, hη, hparts]
  ring_nf
  simp [Complex.I_sq]

/-- The opposite imaginary sign produces the negative momentum. This
identity prevents a convention change from silently changing the fiber. -/
theorem inner_momentum_of_positive_imaginary_shift
    (φ η dφ dη : E) (α : ℝ)
    (hφ : ⟪φ, dφ⟫_ℂ = 0)
    (hη : ⟪η, dη⟫_ℂ = 0)
    (hparts : ⟪φ, dη⟫_ℂ = -⟪η, dφ⟫_ℂ) :
    ⟪(α : ℂ) • (φ + Complex.I • η),
      (-Complex.I) • ((α : ℂ) • (dφ + Complex.I • dη))⟫_ℂ =
      -(2 * (α : ℂ) ^ 2 * ⟪η, dφ⟫_ℂ) := by
  simp only [inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, Complex.conj_ofReal, Complex.conj_I, hφ, hη, hparts]
  ring_nf
  simp [Complex.I_sq]

end ComplexDressing

end Spatial
