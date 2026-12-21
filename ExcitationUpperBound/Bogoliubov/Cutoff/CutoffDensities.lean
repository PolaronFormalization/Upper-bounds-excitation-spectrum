import ExcitationUpperBound.Pekar.SmoothDensityDecay
import ExcitationUpperBound.Analysis.Translation.SpatialCutoffUniformWords
import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordLocalCongruence
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace Spatial.Analysis

def pekarNearDensity (R : ℝ) (x : Spatial.EuclideanSpace3) : ℝ := spatialCutoff R x*pekarSmoothDensity x
def pekarFarDensity (R : ℝ) (x : Spatial.EuclideanSpace3) : ℝ := (1-spatialCutoff R x)*pekarSmoothDensity x

theorem pekarNearDensity_contDiff (R : ℝ) : ContDiff ℝ ∞ (pekarNearDensity R) :=
  (spatialCutoff_contDiff R).mul pekarSmoothDensity_contDiff

theorem pekarFarDensity_contDiff (R : ℝ) : ContDiff ℝ ∞ (pekarFarDensity R) :=
  (contDiff_const.sub (spatialCutoff_contDiff R)).mul pekarSmoothDensity_contDiff

theorem pekarNearDensity_hasCompactSupport (R : ℝ) (hR : 0 < R) : HasCompactSupport (pekarNearDensity R) :=
  (spatialCutoff_hasCompactSupport hR).mul_right

theorem pekarNearDensity_nonneg (R : ℝ) (x : Spatial.EuclideanSpace3) : 0 ≤ pekarNearDensity R x :=
  mul_nonneg (spatialCutoff_nonneg R x) (pekarSmoothDensity_pos x).le

theorem pekarNearDensity_le (R : ℝ) (x : Spatial.EuclideanSpace3) : pekarNearDensity R x ≤ pekarSmoothDensity x :=
  (mul_le_mul_of_nonneg_right (spatialCutoff_le_one R x) (pekarSmoothDensity_pos x).le).trans_eq (one_mul _)

theorem integrable_pekarNearDensity (R : ℝ) (hR : 0 < R) : Integrable (pekarNearDensity R) volume :=
  (pekarNearDensity_contDiff R).continuous.integrable_of_hasCompactSupport (pekarNearDensity_hasCompactSupport R hR)

theorem integral_pekarNearDensity_le_one (R : ℝ) (hR : 0 < R) : (∫ x, pekarNearDensity R x) ≤ 1 := by
  have h := integral_mono_ae (integrable_pekarNearDensity R hR) integrable_pekarSmoothDensity
    (Eventually.of_forall (pekarNearDensity_le R))
  rw [integral_pekarSmoothDensity] at h
  exact h

theorem pekarNearDensity_support (R : ℝ) (hR : 0 < R) :
    tsupport (pekarNearDensity R) ⊆ Metric.closedBall (0 : Spatial.EuclideanSpace3) (2*R) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra hn
  have hz : spatialCutoff R x=0 := spatialCutoff_eq_zero hR (le_of_lt (lt_of_not_ge hn))
  exact hx (by rw [pekarNearDensity,hz,zero_mul])

theorem pekarFarDensity_zero_inside (R : ℝ) (hR : 0 < R) (x : Spatial.EuclideanSpace3) (hx : ‖x‖ ≤ R) :
    pekarFarDensity R x=0 := by
  rw [pekarFarDensity,spatialCutoff_eq_one hR hx,sub_self,zero_mul]

theorem pekarFarDensity_word_zero_inside (R : ℝ) (hR : 0 < R) (w : List (Fin 3))
    (x : Spatial.EuclideanSpace3) (hx : ‖x‖ < R) : coordinateWordDerivative w (pekarFarDensity R) x=0 := by
  have hx' : x ∈ Metric.ball (0 : Spatial.EuclideanSpace3) R := by simpa only [Metric.mem_ball,dist_zero_right] using hx
  have he : pekarFarDensity R =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with z hz
    have hzn : ‖z‖ < R := by simpa only [Metric.mem_ball,dist_zero_right] using hz
    exact pekarFarDensity_zero_inside R hR z hzn.le
  have hd := coordinateWordDerivative_congr_of_eventuallyEq he w
  rw [coordinateWordDerivative_const] at hd
  simpa only [ite_self] using hd

theorem pekarSmoothDensity_word_split (R : ℝ) (w : List (Fin 3)) (x : Spatial.EuclideanSpace3) :
    coordinateWordDerivative w pekarSmoothDensity x=
      coordinateWordDerivative w (pekarNearDensity R) x+coordinateWordDerivative w (pekarFarDensity R) x := by
  have he : pekarFarDensity R=fun y => pekarSmoothDensity y-pekarNearDensity R y := by
    funext y
    dsimp only [pekarFarDensity,pekarNearDensity]
    ring
  rw [he,coordinateWordDerivative_sub pekarSmoothDensity (pekarNearDensity R)
    pekarSmoothDensity_contDiff (pekarNearDensity_contDiff R) w]
  ring

end Spatial.Analysis
