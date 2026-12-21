import ExcitationUpperBound.Analysis.Riesz.RieszHeatKernels
import Mathlib.MeasureTheory.Integral.Bochner.Set
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

/-- The ORIGINAL order-one Riesz kernel split at unit distance. -/
def rieszKernelOneNear (z : Spatial.EuclideanSpace3) : ℝ :=
  (Metric.ball (0 : Spatial.EuclideanSpace3) 1).indicator rieszKernelOne z

def rieszKernelOneFar (z : Spatial.EuclideanSpace3) : ℝ :=
  (Metric.ball (0 : Spatial.EuclideanSpace3) 1)ᶜ.indicator rieszKernelOne z

theorem rieszKernelOne_unit_split (z : Spatial.EuclideanSpace3) :
    rieszKernelOne z=rieszKernelOneNear z+rieszKernelOneFar z := by
  by_cases hz : z ∈ Metric.ball (0 : Spatial.EuclideanSpace3) 1
  · have hc : z ∉ (Metric.ball (0 : Spatial.EuclideanSpace3) 1)ᶜ := by
      simpa only [mem_compl_iff,not_not] using hz
    simp only [rieszKernelOneNear,rieszKernelOneFar,indicator_of_mem hz,
      indicator_of_notMem hc,add_zero]
  · have hc : z ∈ (Metric.ball (0 : Spatial.EuclideanSpace3) 1)ᶜ := hz
    simp only [rieszKernelOneNear,rieszKernelOneFar,indicator_of_notMem hz,
      indicator_of_mem hc,zero_add]

theorem integrable_rieszKernelOneNear : Integrable rieszKernelOneNear volume :=
  (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_ball_rieszKernelOne 1 (by norm_num))

theorem measurable_rieszKernelOneFar : Measurable rieszKernelOneFar :=
  measurable_rieszKernelOne.indicator measurableSet_ball.compl

theorem rieszKernelOne_le_outside_unit (z : Spatial.EuclideanSpace3) (hz : 1 ≤ ‖z‖) :
    rieszKernelOne z ≤ 1/(2*Real.pi^2) := by
  have hsq : 1 ≤ ‖z‖^2 := by nlinarith
  have hp : 0 < 2*Real.pi^2 := by positivity
  change 1/(2*Real.pi^2*‖z‖^2) ≤ 1/(2*Real.pi^2)
  apply (div_le_div_iff₀ (mul_pos hp (by linarith : 0 < ‖z‖^2)) hp).mpr
  nlinarith [mul_le_mul_of_nonneg_left hsq hp.le]

theorem rieszKernelOneFar_norm_bound (z : Spatial.EuclideanSpace3) :
    ‖rieszKernelOneFar z‖ ≤ 1/(2*Real.pi^2) := by
  by_cases hz : z ∈ (Metric.ball (0 : Spatial.EuclideanSpace3) 1)ᶜ
  · rw [rieszKernelOneFar,indicator_of_mem hz,Real.norm_eq_abs,
      abs_of_nonneg (rieszKernelOne_nonneg z)]
    apply rieszKernelOne_le_outside_unit
    have h := hz
    simp only [mem_compl_iff,Metric.mem_ball,dist_zero_right,not_lt] at h
    exact h
  · rw [rieszKernelOneFar,indicator_of_notMem hz,norm_zero]
    positivity

end Spatial.Analysis
