import ExcitationUpperBound.Analysis.CenteredUnitClip
import StrongCoupling.Spatial.Probability.EmpiricalDistanceContinuity
import Mathlib.Analysis.InnerProductSpace.LinearMap
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

def clippedProjectionCoordinate (R : ℝ) (v x : Spatial.EuclideanSpace3) : ℝ :=
  ⟪v,x⟫_ℝ/(2*R)

def clippedProjectionValue (R : ℝ) (v x : Spatial.EuclideanSpace3) : ℝ :=
  (1/2)*centeredUnitClip (clippedProjectionCoordinate R v x)

theorem clippedProjectionCoordinate_lipschitz (R : ℝ) (hR : 1 ≤ R)
    (v : Spatial.EuclideanSpace3) (hv : ‖v‖ ≤ 1) : LipschitzWith 1 (clippedProjectionCoordinate R v) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |clippedProjectionCoordinate R v x-clippedProjectionCoordinate R v y| ≤ 1*dist x y
  rw [one_mul,clippedProjectionCoordinate,clippedProjectionCoordinate,←sub_div,abs_div,
    abs_of_pos (by linarith : 0 < 2*R)]
  apply (div_le_iff₀ (by linarith : 0 < 2*R)).mpr
  have hi : |⟪v,x⟫_ℝ-⟪v,y⟫_ℝ| ≤ dist x y := by
    calc
      _ = |⟪v,x-y⟫_ℝ| := by rw [inner_sub_right]
      _ ≤ ‖v‖*‖x-y‖ := abs_real_inner_le_norm _ _
      _ ≤ 1*‖x-y‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
      _ = _ := by rw [one_mul,dist_eq_norm]
  nlinarith [dist_nonneg (x := x) (y := y)]

theorem clippedProjectionValue_lipschitz (R : ℝ) (hR : 1 ≤ R)
    (v : Spatial.EuclideanSpace3) (hv : ‖v‖ ≤ 1) : LipschitzWith (1/2) (clippedProjectionValue R v) := by
  have hc := centeredUnitClip_lipschitz.comp (clippedProjectionCoordinate_lipschitz R hR v hv)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |(1/2)*centeredUnitClip (clippedProjectionCoordinate R v x)-
    (1/2)*centeredUnitClip (clippedProjectionCoordinate R v y)| ≤ (1/2:ℝ)*dist x y
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : 0 < (1/2:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hh := hc.dist_le_mul x y
  simp only [Real.dist_eq,NNReal.coe_mul,NNReal.coe_one,one_mul,Function.comp_apply] at hh
  convert hh using 1 <;> rfl

def clippedProjectionTest (R : ℝ) (hR : 1 ≤ R) (v : Spatial.EuclideanSpace3)
    (hv : ‖v‖ ≤ 1) : BoundedLipschitzTest where
  toFun := clippedProjectionValue R v
  amplitude := 1/2
  slope := 1/2
  budget := by norm_num
  value_bound := fun x => by
    change |(1/2)*centeredUnitClip (clippedProjectionCoordinate R v x)| ≤ (1/2:ℝ)
    rw [abs_mul,abs_of_pos (by norm_num : 0 < (1/2:ℝ))]
    exact (mul_le_mul_of_nonneg_left (centeredUnitClip_abs_le _) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (mul_one _)
  lipschitz := clippedProjectionValue_lipschitz R hR v hv

theorem clippedProjectionCoordinate_add (R : ℝ) (v x q : Spatial.EuclideanSpace3) :
    clippedProjectionCoordinate R v (x+q)=
      clippedProjectionCoordinate R v x+clippedProjectionCoordinate R v q := by
  simp only [clippedProjectionCoordinate,inner_add_right,add_div]

theorem clippedProjectionValue_increment_nonneg (R : ℝ) (v x q : Spatial.EuclideanSpace3)
    (hq : 0 ≤ clippedProjectionCoordinate R v q) :
    0 ≤ clippedProjectionValue R v (x+q)-clippedProjectionValue R v x := by
  unfold clippedProjectionValue
  rw [clippedProjectionCoordinate_add,←mul_sub]
  exact mul_nonneg (by norm_num) (centeredUnitClip_increment_nonneg _ _ hq)

theorem clippedProjectionValue_increment_lower (R : ℝ) (v x q : Spatial.EuclideanSpace3)
    (hx : |clippedProjectionCoordinate R v x| ≤ (1/2:ℝ)) :
    (1/2)*min (clippedProjectionCoordinate R v q) (1/2) ≤
      clippedProjectionValue R v (x+q)-clippedProjectionValue R v x := by
  unfold clippedProjectionValue
  rw [clippedProjectionCoordinate_add,←mul_sub]
  exact mul_le_mul_of_nonneg_left (centeredUnitClip_increment_lower _ _ (abs_le.mp hx).1
    (abs_le.mp hx).2) (by norm_num)

end Spatial.Analysis
