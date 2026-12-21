module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar momentum displacement in a joint momentum-number space

The final coordinate is the number coordinate and is unchanged. The first
three coordinates are shifted by the corresponding real momentum component.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace

namespace Spatial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Multiplication by a fixed momentum in the first three joint coordinates. -/
def momentumDisplacementLinear (P : EuclideanSpace ℝ (Fin 3)) :
    H →ₗ[ℂ] PiLp 2 (fun _ : Fin 3 ⊕ Unit => H) :=
  (WithLp.linearEquiv 2 ℂ (Fin 3 ⊕ Unit → H)).symm.toLinearMap.comp
    (LinearMap.pi fun i => match i with
      | .inl j => (P j : ℂ) • LinearMap.id
      | .inr _ => 0)

@[simp] theorem momentumDisplacementLinear_momentum
    (P : EuclideanSpace ℝ (Fin 3)) (u : H) (j : Fin 3) :
    momentumDisplacementLinear P u (.inl j) = (P j : ℂ) • u := rfl

@[simp] theorem momentumDisplacementLinear_number
    (P : EuclideanSpace ℝ (Fin 3)) (u : H) (i : Unit) :
    momentumDisplacementLinear P u (.inr i) = 0 := rfl

theorem momentumDisplacementLinear_norm_sq
    (P : EuclideanSpace ℝ (Fin 3)) (u : H) :
    ‖momentumDisplacementLinear P u‖ ^ 2 = ‖P‖ ^ 2 * ‖u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  change (∑ j : Fin 3, ‖(P j : ℂ) • u‖ ^ 2) +
    (∑ _ : Unit, ‖(0 : H)‖ ^ 2) = ‖P‖ ^ 2 * ‖u‖ ^ 2
  simp only [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, norm_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_mul, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The momentum displacement is a bounded linear map, with exact norm scaling. -/
def momentumDisplacement (P : EuclideanSpace ℝ (Fin 3)) :
    H →L[ℂ] PiLp 2 (fun _ : Fin 3 ⊕ Unit => H) :=
  (momentumDisplacementLinear P).mkContinuous ‖P‖ (by
    intro u
    have hsq := momentumDisplacementLinear_norm_sq P u
    nlinarith [norm_nonneg (momentumDisplacementLinear P u), norm_nonneg P,
      norm_nonneg u, mul_nonneg (norm_nonneg P) (norm_nonneg u)])

@[simp] theorem momentumDisplacement_apply
    (P : EuclideanSpace ℝ (Fin 3)) (u : H) :
    momentumDisplacement P u = momentumDisplacementLinear P u := rfl

theorem momentumDisplacement_norm_sq
    (P : EuclideanSpace ℝ (Fin 3)) (u : H) :
    ‖momentumDisplacement P u‖ ^ 2 = ‖P‖ ^ 2 * ‖u‖ ^ 2 :=
  momentumDisplacementLinear_norm_sq P u

theorem inner_momentumDisplacement_right
    (P : EuclideanSpace ℝ (Fin 3))
    (x : PiLp 2 (fun _ : Fin 3 ⊕ Unit => H)) (u : H) :
    ⟪x, momentumDisplacement P u⟫_ℂ =
      ∑ j : Fin 3, (P j : ℂ) * ⟪x (.inl j), u⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [momentumDisplacement_apply, momentumDisplacementLinear_momentum,
    momentumDisplacementLinear_number, inner_smul_right,
    Fintype.sum_unique, inner_zero_right, add_zero]

theorem inner_momentumDisplacement_left
    (P : EuclideanSpace ℝ (Fin 3)) (u : H)
    (x : PiLp 2 (fun _ : Fin 3 ⊕ Unit => H)) :
    ⟪momentumDisplacement P u, x⟫_ℂ =
      ∑ j : Fin 3, (P j : ℂ) * ⟪u, x (.inl j)⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [momentumDisplacement_apply, momentumDisplacementLinear_momentum,
    momentumDisplacementLinear_number, inner_smul_left, Complex.conj_ofReal,
    Fintype.sum_unique, inner_zero_left, add_zero]

theorem momentumDisplacement_inner
    (P : EuclideanSpace ℝ (Fin 3)) (u v : H) :
    ⟪momentumDisplacement P u, momentumDisplacement P v⟫_ℂ =
      (‖P‖ ^ 2 : ℝ) * ⟪u, v⟫_ℂ := by
  rw [inner_momentumDisplacement_right]
  simp only [momentumDisplacement_apply, momentumDisplacementLinear_momentum,
    inner_smul_left, Complex.conj_ofReal]
  have hP : ((‖P‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin 3, (P j : ℂ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, Complex.ofReal_sum, Complex.ofReal_pow]
  rw [hP, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

@[simp] theorem momentumDisplacement_zero (u : H) :
    momentumDisplacement (0 : EuclideanSpace ℝ (Fin 3)) u = 0 := by
  apply WithLp.ofLp_injective 2
  funext i
  cases i with
  | inl j => simp
  | inr j => cases j; rfl

omit [InnerProductSpace ℂ H] in
/-- Elementary graph comparison before or after a fixed momentum shift. -/
theorem norm_sq_le_two_shifted_norm_sq (x y : H) :
    ‖x‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have htriangle : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  have hsum : 0 ≤ ‖x - y‖ + ‖y‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [sq_nonneg (‖x - y‖ - ‖y‖),
    mul_nonneg (sub_nonneg.mpr htriangle) (add_nonneg hsum (norm_nonneg x))]

end Spatial
