import StrongCoupling.Spatial.Probability.FiniteBoundedLipschitzDistance
noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

def normalizedBoundedLipschitzTest (g : Spatial.EuclideanSpace3 → ℝ)
    (A L : ℝ≥0) (hA : ∀ x, |g x| ≤ A) (hL : LipschitzWith L g) : BoundedLipschitzTest := by
  let C : ℝ≥0 := A+L+1
  have hC : 0 < (C:ℝ) := by dsimp only [C]; simp only [NNReal.coe_add,NNReal.coe_one]; positivity
  refine {
    toFun := fun x => g x/(C:ℝ)
    amplitude := A/C
    slope := L/C
    budget := ?_
    value_bound := ?_
    lipschitz := ?_ }
  · change (A:ℝ)/(C:ℝ)+(L:ℝ)/(C:ℝ) ≤ 1
    rw [←add_div]
    apply (div_le_iff₀ hC).mpr
    dsimp only [C]
    simp only [NNReal.coe_add,NNReal.coe_one]
    linarith
  · intro x
    change |g x/(C:ℝ)| ≤ (A:ℝ)/(C:ℝ)
    rw [abs_div,abs_of_pos hC]
    exact div_le_div_of_nonneg_right (hA x) hC.le
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change |g x/(C:ℝ)-g y/(C:ℝ)| ≤ ((L:ℝ)/(C:ℝ))*dist x y
    rw [←sub_div,abs_div,abs_of_pos hC]
    have hxy : |g x-g y| ≤ (L:ℝ)*dist x y := by
      simpa only [Real.dist_eq] using hL.dist_le_mul x y
    exact (div_le_div_of_nonneg_right hxy hC.le).trans_eq (by ring)

theorem boundedLipschitzDistance_bounded_lipschitz_test
    (g : Spatial.EuclideanSpace3 → ℝ) (A L : ℝ≥0)
    (hA : ∀ x, |g x| ≤ A) (hL : LipschitzWith L g)
    (ν σ : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] [IsFiniteMeasure σ] :
    |(∫ x, g x ∂ν)-(∫ x, g x ∂σ)| ≤
      ((A:ℝ)+(L:ℝ)+1)*boundedLipschitzDistance ν σ := by
  let C : ℝ≥0 := A+L+1
  have hC : 0 < (C:ℝ) := by dsimp only [C]; simp only [NNReal.coe_add,NNReal.coe_one]; positivity
  have h := boundedLipschitzDistance_test_le_finite ν σ (normalizedBoundedLipschitzTest g A L hA hL)
  change |(∫ x, g x/(C:ℝ) ∂ν)-(∫ x, g x/(C:ℝ) ∂σ)| ≤ boundedLipschitzDistance ν σ at h
  rw [integral_div,integral_div,←sub_div,abs_div,abs_of_pos hC] at h
  have hs := (div_le_iff₀ hC).mp h
  simpa only [C,NNReal.coe_add,NNReal.coe_one,mul_comm] using hs

end Spatial.Analysis
