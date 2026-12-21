module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Quantitative off-diagonal Gram perturbations in a complex Hilbert space. -/

public section

namespace Spatial.Analysis

open scoped InnerProductSpace

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem norm_inner_self_complex (u : H) : ‖⟪u,u⟫_ℂ‖ = ‖u‖^2 := by
  rw [inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm]

theorem norm_le_sqrt_mul_of_norm_sq_le (u : H) (v : G) {A : ℝ} (hA : 0 ≤ A)
    (hu : ‖u‖^2 ≤ A * ‖v‖^2) : ‖u‖ ≤ Real.sqrt A * ‖v‖ := by
  have hs : (Real.sqrt A * ‖v‖)^2 = A * ‖v‖^2 := by rw [mul_pow, Real.sq_sqrt hA]
  nlinarith [mul_nonneg (Real.sqrt_nonneg A) (norm_nonneg v), norm_nonneg u]

theorem norm_sq_le_of_gram_error (u : H) (v : G) (a E : ℝ)
    (hu : ‖⟪u,u⟫_ℂ - (a : ℂ) * ⟪v,v⟫_ℂ‖ ≤ E * ‖v‖^2) :
    ‖u‖^2 ≤ (|a| + E) * ‖v‖^2 := by
  calc
    _ = ‖⟪u,u⟫_ℂ‖ := (norm_inner_self_complex u).symm
    _ ≤ ‖⟪u,u⟫_ℂ - (a : ℂ) * ⟪v,v⟫_ℂ‖ + ‖(a : ℂ) * ⟪v,v⟫_ℂ‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ E * ‖v‖^2 + ‖(a : ℂ) * ⟪v,v⟫_ℂ‖ := add_le_add hu le_rfl
    _ = _ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inner_self_complex]; ring

theorem inner_sub_real_smul_error (u v a b : H) {t : ℝ} (ht : 0 ≤ t) :
    ‖⟪u - (t : ℂ) • a, v - (t : ℂ) • b⟫_ℂ - ⟪u,v⟫_ℂ‖ ≤
      t * (‖a‖ * ‖v‖ + ‖u‖ * ‖b‖) + t^2 * (‖a‖ * ‖b‖) := by
  have he : ⟪u - (t : ℂ) • a, v - (t : ℂ) • b⟫_ℂ - ⟪u,v⟫_ℂ =
      -(t : ℂ) * ⟪a,v⟫_ℂ - (t : ℂ) * ⟪u,b⟫_ℂ + (t : ℂ)^2 * ⟪a,b⟫_ℂ := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    ring
  rw [he]
  calc
    _ ≤ (‖-(t : ℂ) * ⟪a,v⟫_ℂ‖ + ‖(t : ℂ) * ⟪u,b⟫_ℂ‖) + ‖(t : ℂ)^2 * ⟪a,b⟫_ℂ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ = (t * ‖⟪a,v⟫_ℂ‖ + t * ‖⟪u,b⟫_ℂ‖) + t^2 * ‖⟪a,b⟫_ℂ‖ := by
      simp only [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    _ ≤ (t * (‖a‖*‖v‖) + t * (‖u‖*‖b‖)) + t^2 * (‖a‖*‖b‖) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (norm_inner_le_norm a v) ht)
        (mul_le_mul_of_nonneg_left (norm_inner_le_norm u b) ht))
        (mul_le_mul_of_nonneg_left (norm_inner_le_norm a b) (sq_nonneg t))
    _ = _ := by ring

/-- Both correction cross terms and the quadratic remainder follow from
the original ambient vector norms, uniformly for arbitrary complex inputs. -/
theorem gram_perturbation_bound (u v a b : H) (U V : G) (s E B : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (hgram : ‖⟪u,v⟫_ℂ - (s : ℂ) * ⟪U,V⟫_ℂ‖ ≤ E * (‖U‖*‖V‖))
    (hu : ‖u‖^2 ≤ (|s|+E)*‖U‖^2) (hv : ‖v‖^2 ≤ (|s|+E)*‖V‖^2)
    (ha : ‖a‖^2 ≤ B*‖U‖^2) (hb : ‖b‖^2 ≤ B*‖V‖^2) :
    ‖⟪u-(t:ℂ)•a,v-(t:ℂ)•b⟫_ℂ - (s:ℂ)*⟪U,V⟫_ℂ‖ ≤
      (E + 2*t*Real.sqrt (|s|+E)*Real.sqrt B + t^2*B) * (‖U‖*‖V‖) := by
  have h0 : 0 ≤ |s|+E := add_nonneg (abs_nonneg _) hE
  have hUn := norm_le_sqrt_mul_of_norm_sq_le u U h0 hu
  have hVn := norm_le_sqrt_mul_of_norm_sq_le v V h0 hv
  have hAn := norm_le_sqrt_mul_of_norm_sq_le a U hB ha
  have hBn := norm_le_sqrt_mul_of_norm_sq_le b V hB hb
  have hc := inner_sub_real_smul_error u v a b ht
  have hcross : ‖⟪u-(t:ℂ)•a,v-(t:ℂ)•b⟫_ℂ - ⟪u,v⟫_ℂ‖ ≤
      (2*t*Real.sqrt (|s|+E)*Real.sqrt B+t^2*B)*(‖U‖*‖V‖) := by
    apply hc.trans
    calc
      _ ≤ t * ((Real.sqrt B*‖U‖)*(Real.sqrt (|s|+E)*‖V‖) +
          (Real.sqrt (|s|+E)*‖U‖)*(Real.sqrt B*‖V‖)) +
          t^2*((Real.sqrt B*‖U‖)*(Real.sqrt B*‖V‖)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul hAn hVn (norm_nonneg _) (by positivity))
            (mul_le_mul hUn hBn (norm_nonneg _) (by positivity))) ht)
          (mul_le_mul_of_nonneg_left (mul_le_mul hAn hBn (norm_nonneg _) (by positivity)) (sq_nonneg t))
      _ = (2*t*Real.sqrt (|s|+E)*Real.sqrt B+t^2*(Real.sqrt B)^2)*(‖U‖*‖V‖) := by ring
      _ = _ := by rw [Real.sq_sqrt hB]
  exact (norm_sub_le_norm_sub_add_norm_sub _ ⟪u,v⟫_ℂ _).trans
    ((add_le_add hcross hgram).trans_eq (by ring))

end Spatial.Analysis
