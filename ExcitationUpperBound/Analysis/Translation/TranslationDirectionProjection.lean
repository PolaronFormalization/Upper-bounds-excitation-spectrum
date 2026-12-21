import ExcitationUpperBound.Analysis.ClippedProjectionTest
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

def translationUnitDirection (q : Spatial.EuclideanSpace3) : Spatial.EuclideanSpace3 := ‖q‖⁻¹ • q

theorem translationUnitDirection_norm (q : Spatial.EuclideanSpace3) (hq : q ≠ 0) :
    ‖translationUnitDirection q‖=1 := by
  rw [translationUnitDirection,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]

theorem translationUnitDirection_inner (q : Spatial.EuclideanSpace3) (hq : q ≠ 0) :
    ⟪translationUnitDirection q,q⟫_ℝ=‖q‖ := by
  rw [translationUnitDirection,real_inner_smul_left,real_inner_self_eq_norm_sq]
  calc
    _ = (‖q‖⁻¹*‖q‖)*‖q‖ := by ring
    _ = _ := by rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq),one_mul]

theorem clippedProjectionCoordinate_direction (R : ℝ) (q : Spatial.EuclideanSpace3) (hq : q ≠ 0) :
    clippedProjectionCoordinate R (translationUnitDirection q) q=‖q‖/(2*R) := by
  rw [clippedProjectionCoordinate,translationUnitDirection_inner q hq]

theorem clippedProjectionCoordinate_ball (R : ℝ) (hR : 0 < R)
    (q : Spatial.EuclideanSpace3) (hq : q ≠ 0) (x : Spatial.EuclideanSpace3)
    (hx : x ∈ Metric.closedBall (0 : Spatial.EuclideanSpace3) R) :
    |clippedProjectionCoordinate R (translationUnitDirection q) x| ≤ (1/2:ℝ) := by
  have hxn : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
  have hi := abs_real_inner_le_norm (translationUnitDirection q) x
  rw [translationUnitDirection_norm q hq,one_mul] at hi
  rw [clippedProjectionCoordinate,abs_div,abs_of_pos (by positivity : 0 < 2*R)]
  apply (div_le_iff₀ (by positivity : 0 < 2*R)).mpr
  linarith only [hi,hxn]

theorem clippedProjectionValue_direction_nonneg (R : ℝ) (hR : 0 < R)
    (q : Spatial.EuclideanSpace3) (hq : q ≠ 0) (x : Spatial.EuclideanSpace3) :
    0 ≤ clippedProjectionValue R (translationUnitDirection q) (x+q)-
      clippedProjectionValue R (translationUnitDirection q) x := by
  apply clippedProjectionValue_increment_nonneg
  rw [clippedProjectionCoordinate_direction R q hq]
  exact div_nonneg (norm_nonneg _) (by positivity)

theorem clippedProjectionValue_direction_lower (R : ℝ) (hR : 0 < R) (s : ℝ)
    (q : Spatial.EuclideanSpace3) (hq : q ≠ 0) (hs : s ≤ ‖q‖)
    (x : Spatial.EuclideanSpace3) (hx : x ∈ Metric.closedBall (0 : Spatial.EuclideanSpace3) R) :
    (1/2)*min (s/(2*R)) (1/2) ≤ clippedProjectionValue R (translationUnitDirection q) (x+q)-
      clippedProjectionValue R (translationUnitDirection q) x := by
  have h := clippedProjectionValue_increment_lower R (translationUnitDirection q) x q
    (clippedProjectionCoordinate_ball R hR q hq x hx)
  rw [clippedProjectionCoordinate_direction R q hq] at h
  exact (mul_le_mul_of_nonneg_left
    (min_le_min (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ 2*R)) le_rfl)
    (by norm_num : (0:ℝ) ≤ 1/2)).trans h

end Spatial.Analysis
