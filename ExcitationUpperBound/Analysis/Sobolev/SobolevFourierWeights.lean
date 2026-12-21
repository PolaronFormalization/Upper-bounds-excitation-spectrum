import ExcitationUpperBound.Analysis.Sobolev.SobolevFourierMultipliers
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Elementary finite polynomial weights on the existing bounded Sobolev
multiindices. No analytic norm equivalence is assumed here.
-/
noncomputable section
open Finset
namespace Spatial.Analysis

/-- The finite sum of the actual squared coordinate monomials. -/
def sobolevFourierWeight (m : ℕ) (k : Spatial.EuclideanSpace3) : ℝ :=
  ∑ β : SobolevMultiIndex m, ‖(sobolevCoordinateMonomial β k : ℂ)‖ ^ 2

lemma sobolevFourierWeight_nonneg (m : ℕ) (k : Spatial.EuclideanSpace3) :
    0 ≤ sobolevFourierWeight m k :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma sobolevCoordinateMonomial_norm_sq {m : ℕ} (β : SobolevMultiIndex m)
    (k : Spatial.EuclideanSpace3) :
    ‖(sobolevCoordinateMonomial β k : ℂ)‖ ^ 2 =
      ∏ j : Fin 3, ((k j) ^ 2) ^ β.val j := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold sobolevCoordinateMonomial
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl (fun j _ => pow_right_comm (k j) (β.val j) 2)

lemma sobolevCoordinateMonomial_norm_sq_le {m : ℕ} (β : SobolevMultiIndex m)
    (k : Spatial.EuclideanSpace3) :
    ‖(sobolevCoordinateMonomial β k : ℂ)‖ ^ 2 ≤ (1 + ‖k‖ ^ 2) ^ m := by
  have hB : 1 ≤ 1 + ‖k‖ ^ 2 := by nlinarith [sq_nonneg ‖k‖]
  have hj (j : Fin 3) : (k j) ^ 2 ≤ 1 + ‖k‖ ^ 2 := by
    have hn : |k j| ≤ ‖k‖ := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le k j)
    nlinarith [norm_nonneg k, abs_nonneg (k j), sq_abs (k j)]
  rw [sobolevCoordinateMonomial_norm_sq]
  calc
    (∏ j : Fin 3, ((k j) ^ 2) ^ β.val j) ≤
        ∏ j : Fin 3, (1 + ‖k‖ ^ 2) ^ β.val j :=
      Finset.prod_le_prod₀ (fun j _ => pow_nonneg (sq_nonneg _) _)
        (fun j _ => pow_le_pow_left₀ (sq_nonneg _) (hj j) _)
    _ = (1 + ‖k‖ ^ 2) ^ β.degree := by rw [Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ (1 + ‖k‖ ^ 2) ^ m := pow_le_pow_right₀ hB β.property

/-- A dimension-free finite-count upper constant, using exactly the admitted indices. -/
theorem sobolevFourierWeight_le (m : ℕ) (k : Spatial.EuclideanSpace3) :
    sobolevFourierWeight m k ≤
      (Fintype.card (SobolevMultiIndex m) : ℝ) * (1 + ‖k‖ ^ 2) ^ m := by
  unfold sobolevFourierWeight
  calc
    _ ≤ ∑ _β : SobolevMultiIndex m, (1 + ‖k‖ ^ 2) ^ m :=
      Finset.sum_le_sum (fun β _ => sobolevCoordinateMonomial_norm_sq_le β k)
    _ = _ := by simp

/-- The pure degree-`m` index on one axis is an element of the original carrier. -/
def SobolevMultiIndex.pureAxis (m : ℕ) (j : Fin 3) : SobolevMultiIndex m :=
  ⟨fun i => if i = j then m else 0, by simp⟩

lemma sobolevCoordinateMonomial_pureAxis (m : ℕ) (j : Fin 3)
    (k : Spatial.EuclideanSpace3) :
    sobolevCoordinateMonomial (SobolevMultiIndex.pureAxis m j) k = (k j) ^ m := by
  classical
  change (∏ i : Fin 3, (k i) ^ (if i = j then m else 0)) = (k j) ^ m
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

lemma one_le_sobolevFourierWeight (m : ℕ) (k : Spatial.EuclideanSpace3) :
    1 ≤ sobolevFourierWeight m k := by
  have h := Finset.single_le_sum
    (fun β (_ : β ∈ (Finset.univ : Finset (SobolevMultiIndex m))) =>
      sq_nonneg ‖(sobolevCoordinateMonomial β k : ℂ)‖)
    (Finset.mem_univ (SobolevMultiIndex.zero m))
  simpa only [sobolevCoordinateMonomial, SobolevMultiIndex.zero, pow_zero,
    Finset.prod_const_one, Complex.ofReal_one, norm_one, one_pow, sobolevFourierWeight] using h

lemma pureAxis_pow_le_sobolevFourierWeight (m : ℕ) (j : Fin 3)
    (k : Spatial.EuclideanSpace3) :
    ((k j) ^ 2) ^ m ≤ sobolevFourierWeight m k := by
  have h := Finset.single_le_sum
    (fun β (_ : β ∈ (Finset.univ : Finset (SobolevMultiIndex m))) =>
      sq_nonneg ‖(sobolevCoordinateMonomial β k : ℂ)‖)
    (Finset.mem_univ (SobolevMultiIndex.pureAxis m j))
  rw [sobolevCoordinateMonomial_pureAxis, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    pow_right_comm] at h
  exact h

/-- The reverse comparison uses the largest of `1,k₀²,k₁²,k₂²`. Each of its
`m`th powers is one of the admitted pure moments (also when `m = 0`). -/
theorem polynomialWeight_le_sobolevFourierWeight (m : ℕ) (k : Spatial.EuclideanSpace3) :
    (1 + ‖k‖ ^ 2) ^ m ≤ (4 : ℝ) ^ m * sobolevFourierWeight m k := by
  classical
  let q : Fin 4 → ℝ := ![1, (k 0) ^ 2, (k 1) ^ 2, (k 2) ^ 2]
  obtain ⟨i, _hi, hmax⟩ := Finset.exists_max_image Finset.univ q
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty)
  have hsum : (∑ j : Fin 4, q j) = 1 + ‖k‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [q, Fin.sum_univ_succ]
    <;> ring
  have hB : 1 + ‖k‖ ^ 2 ≤ 4 * q i := by
    rw [← hsum]
    calc
      _ ≤ ∑ _j : Fin 4, q i := Finset.sum_le_sum (fun j hj => hmax j hj)
      _ = _ := by simp
  have hpower : (q i) ^ m ≤ sobolevFourierWeight m k := by
    fin_cases i
    · simpa [q] using one_le_sobolevFourierWeight m k
    · simpa [q] using
        pureAxis_pow_le_sobolevFourierWeight m 0 k
    · simpa [q] using
        pureAxis_pow_le_sobolevFourierWeight m 1 k
    · simpa [q] using
        pureAxis_pow_le_sobolevFourierWeight m 2 k
  calc
    (1 + ‖k‖ ^ 2) ^ m ≤ (4 * q i) ^ m :=
      pow_le_pow_left₀ (by positivity) hB m
    _ = (4 : ℝ) ^ m * (q i) ^ m := mul_pow _ _ _
    _ ≤ (4 : ℝ) ^ m * sobolevFourierWeight m k :=
      mul_le_mul_of_nonneg_left hpower (by positivity)

end Spatial.Analysis
