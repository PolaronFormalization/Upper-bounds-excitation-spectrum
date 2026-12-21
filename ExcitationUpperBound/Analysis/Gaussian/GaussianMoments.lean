module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian moments and their exact scaling

These elementary integral lemmas underlie the Gaussian power counting in
Sections 5.3 and 6.2 of the blueprint. Integrability is proved before the
moments are used as finite constants.
-/

public section

open MeasureTheory

namespace Spatial

/-- Every nonnegative integer power is bounded by a constant times a
Gaussian of half the decay rate. -/
theorem exists_gaussian_polynomial_bound (m : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      r ^ m * Real.exp (-b * r ^ 2) ≤ C * Real.exp (-(b / 2) * r ^ 2) := by
  let a : ℝ := b / 2
  have ha : 0 < a := div_pos hb (by norm_num)
  let C : ℝ := (m.factorial : ℝ) / a ^ m
  have hC : 0 ≤ C := div_nonneg (Nat.cast_nonneg _) (pow_pos ha m).le
  refine ⟨1 + C, by linarith, ?_⟩
  intro r _hr
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hpow := (div_le_iff₀ hfac).mp
    (Real.pow_div_factorial_le_exp (a * r ^ 2) (mul_nonneg ha.le (sq_nonneg r)) m)
  have hpow' : a ^ m * (r ^ m) ^ 2 ≤ Real.exp (a * r ^ 2) * (m.factorial : ℝ) := by
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm 2 m] using hpow
  have hbound : (r ^ m) ^ 2 ≤ C * Real.exp (a * r ^ 2) := by
    have h := (le_div_iff₀ (pow_pos ha m)).mpr (by simpa [mul_comm] using hpow')
    simpa [C, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hpoly : r ^ m ≤ 1 + C * Real.exp (a * r ^ 2) := by
    nlinarith only [hbound, sq_nonneg (r ^ m - 1 / 2)]
  have hexp : Real.exp (-b * r ^ 2) ≤ Real.exp (-a * r ^ 2) := by
    apply Real.exp_le_exp.mpr
    dsimp [a]
    nlinarith [sq_nonneg r]
  have hexact : Real.exp (a * r ^ 2) * Real.exp (-b * r ^ 2) =
      Real.exp (-a * r ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [a]
    ring
  calc
    r ^ m * Real.exp (-b * r ^ 2) ≤
        (1 + C * Real.exp (a * r ^ 2)) * Real.exp (-b * r ^ 2) :=
      mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = Real.exp (-b * r ^ 2) + C * Real.exp (-a * r ^ 2) := by
      rw [add_mul, one_mul, mul_assoc, hexact]
    _ ≤ Real.exp (-a * r ^ 2) + C * Real.exp (-a * r ^ 2) := add_le_add hexp le_rfl
    _ = (1 + C) * Real.exp (-(b / 2) * r ^ 2) := by dsimp [a]; ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem gaussian_norm_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : V => Real.exp (-b * ‖x‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := V) (b := (b : ℂ)) (by simpa using hb) 0 0).re
  convert h using 1
  ext x
  simp [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    Complex.exp_ofReal_re]

/-- Every integer Gaussian moment is an actual integrable function on the
finite-dimensional Euclidean Hilbert space. -/
theorem gaussian_moment_integrable (m : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : V => ‖x‖ ^ m * Real.exp (-b * ‖x‖ ^ 2)) := by
  obtain ⟨C, _, hbound⟩ := exists_gaussian_polynomial_bound m hb
  apply ((gaussian_norm_integrable (V := V) (b := b / 2) (by linarith)).const_mul C).mono'
  · exact (by fun_prop : Continuous (fun x : V => ‖x‖ ^ m * Real.exp (-b * ‖x‖ ^ 2))).aestronglyMeasurable
  · filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) m)
      (Real.exp_pos _).le)]
    exact hbound ‖x‖ (norm_nonneg x)

/-- The finite moment used as a fixed constant in Gaussian error estimates. -/
noncomputable def gaussianMoment (m : ℕ) (b : ℝ) : ℝ :=
  ∫ x : V, ‖x‖ ^ m * Real.exp (-b * ‖x‖ ^ 2)

theorem gaussianMoment_nonneg (m : ℕ) (b : ℝ) :
    0 ≤ gaussianMoment (V := V) m b :=
  integral_nonneg (fun x => mul_nonneg (pow_nonneg (norm_nonneg x) m) (Real.exp_pos _).le)

/-- Exact dimension-plus-degree scaling of a Gaussian moment. The positive
decay assumption ensures these are finite integrals of integrable functions. -/
theorem gaussianMoment_scaled (m : ℕ) {b α : ℝ} (_hb : 0 < b) (hα : 0 < α) :
    (∫ x : V, ‖x‖ ^ m * Real.exp (-b * α ^ 2 * ‖x‖ ^ 2)) =
      (α ^ (Module.finrank ℝ V + m))⁻¹ * gaussianMoment (V := V) m b := by
  let f : V → ℝ := fun x => ‖x‖ ^ m * Real.exp (-b * ‖x‖ ^ 2)
  have hscale (x : V) : f (α • x) =
      α ^ m * (‖x‖ ^ m * Real.exp (-b * α ^ 2 * ‖x‖ ^ 2)) := by
    simp only [f, norm_smul, Real.norm_eq_abs, abs_of_pos hα, mul_pow]
    rw [mul_assoc]
    congr 3
    ring
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure V) f α (hR := hα.le)
  simp_rw [hscale] at h
  rw [integral_const_mul] at h
  change α ^ m * (∫ x : V, ‖x‖ ^ m * Real.exp (-b * α ^ 2 * ‖x‖ ^ 2)) =
    (α ^ Module.finrank ℝ V)⁻¹ * gaussianMoment (V := V) m b at h
  apply (mul_left_cancel₀ (pow_ne_zero m hα.ne'))
  rw [h, pow_add]
  field_simp

/-- The normalization of the leading Gaussian. -/
theorem gaussianMoment_zero {b : ℝ} (hb : 0 < b) :
    gaussianMoment (V := V) 0 b =
      (Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2) := by
  simp only [gaussianMoment, pow_zero, one_mul]
  exact GaussianFourier.integral_rexp_neg_mul_sq_norm hb

/-- Gaussian domination proves both Bochner integrability and the precise
dimension-plus-degree bound for a vector-valued remainder integral. -/
theorem gaussian_dominated_integrable_and_integral_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : V → E) (hf : AEStronglyMeasurable f) (m : ℕ)
    {C b α : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hbound : ∀ᵐ x : V, ‖f x‖ ≤
      C * (‖x‖ ^ m * Real.exp (-b * α ^ 2 * ‖x‖ ^ 2))) :
    Integrable f ∧ ‖∫ x : V, f x‖ ≤
      C * (α ^ (Module.finrank ℝ V + m))⁻¹ * gaussianMoment (V := V) m b := by
  have hdom : Integrable (fun x : V =>
      C * (‖x‖ ^ m * Real.exp (-b * α ^ 2 * ‖x‖ ^ 2))) := by
    simpa only [neg_mul] using
      (gaussian_moment_integrable (V := V) m
        (mul_pos hb (pow_pos hα 2))).const_mul C
  refine ⟨hdom.mono' hf hbound, ?_⟩
  calc
    ‖∫ x : V, f x‖ ≤
        ∫ x : V, C * (‖x‖ ^ m * Real.exp (-b * α ^ 2 * ‖x‖ ^ 2)) :=
      norm_integral_le_of_norm_le hdom hbound
    _ = C * (α ^ (Module.finrank ℝ V + m))⁻¹ * gaussianMoment (V := V) m b := by
      rw [integral_const_mul, gaussianMoment_scaled m hb hα, mul_assoc]

end Spatial
