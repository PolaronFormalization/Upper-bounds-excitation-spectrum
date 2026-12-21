module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace Spatial.Analysis

/-- Interpolation of a small algebraic bound with a strong localization
bound. Zero values are included explicitly. -/
theorem min_le_geometric_interpolation {a b p : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    min a b ≤ a ^ p * b ^ (1 - p) := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    by_cases hz : a = 0
    · rw [hz]
      positivity
    have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
    calc
      a = a ^ p * a ^ (1 - p) := by rw [← Real.rpow_add hap]; simp
      _ ≤ a ^ p * b ^ (1 - p) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hq) (Real.rpow_nonneg ha _)
  · rw [min_eq_right hba]
    by_cases hz : b = 0
    · rw [hz]
      positivity
    have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hz)
    calc
      b = b ^ p * b ^ (1 - p) := by rw [← Real.rpow_add hbp]; simp
      _ ≤ a ^ p * b ^ (1 - p) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb hba hp) (Real.rpow_nonneg hb _)

theorem le_geometric_interpolation {x a b N p : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hN : 0 ≤ N) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hxa : x ≤ a * N) (hxb : x ≤ b * N) :
    x ≤ a ^ p * b ^ (1 - p) * N := by
  apply (le_min hxa hxb).trans
  rw [← min_mul_of_nonneg a b hN]
  exact mul_le_mul_of_nonneg_right (min_le_geometric_interpolation ha hb hp hp1) hN

/-- Fractional radial factors are reduced to integer Gaussian moments
after the physical α-rescaling. -/
theorem rpow_le_one_add {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    x ^ p ≤ 1 + x := by
  by_cases hx1 : x ≤ 1
  · exact (Real.rpow_le_one hx hx1 hp).trans (by linarith)
  · exact (Real.rpow_le_self_of_one_le (le_of_not_ge hx1) hp1).trans (by linarith)

theorem radial_rpow_scaled_bound {r α p : ℝ}
    (hr : 0 ≤ r) (hα : 0 < α) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    r ^ p ≤ α ^ (-p) * (1 + α * r) := by
  have h := rpow_le_one_add (mul_nonneg hα.le hr) hp hp1
  have he : r ^ p = α ^ (-p) * (α * r) ^ p := by
    rw [Real.mul_rpow hα.le hr, ← mul_assoc, ← Real.rpow_add hα]
    simp
  rw [he]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hα.le _)

end Spatial.Analysis
