import ExcitationUpperBound.Analysis.Riesz.RieszExponentialKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

theorem continuous_rieszBoundedDensityConvolution_of_exp
    (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : Continuous ρ)
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hbound : ∀ x, |ρ x| ≤ B*Real.exp (-a*‖x‖)) :
    Continuous (rieszBoundedDensityConvolution ρ) := by
  rw [continuous_iff_continuousAt]
  intro y
  change Tendsto (fun x => ∫ z, rieszKernelOne z*ρ (x-z)) (𝓝 y)
    (𝓝 (∫ z, rieszKernelOne z*ρ (y-z)))
  let K : ℝ := B*Real.exp (a*(‖y‖+1))
  let g (z : Spatial.EuclideanSpace3) : ℝ := K*(‖rieszKernelOne z‖*Real.exp (-a*‖z‖))
  have hg : Integrable g volume := (integrable_rieszKernelOne_exp ha).const_mul K
  apply tendsto_integral_filter_of_dominated_convergence g
  · apply Eventually.of_forall
    intro x
    have hc : Continuous (fun z : Spatial.EuclideanSpace3 => ρ (x-z)) :=
      hρ.comp (continuous_const.sub continuous_id)
    exact measurable_rieszKernelOne.aestronglyMeasurable.mul hc.aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds y (by norm_num : (0:ℝ) < 1)] with x hx
    filter_upwards [] with z
    have hx' : dist x y ≤ 1 := (Metric.mem_ball.mp hx).le
    have hs := spatial_exp_difference_local_bound ha.le x y z hx'
    have hb : ‖ρ (x-z)‖ ≤ B*Real.exp (-a*‖x-z‖) := by
      simpa only [Real.norm_eq_abs] using hbound (x-z)
    calc
      ‖rieszKernelOne z*ρ (x-z)‖ = ‖rieszKernelOne z‖*‖ρ (x-z)‖ := norm_mul _ _
      _ ≤ ‖rieszKernelOne z‖*(B*Real.exp (-a*‖x-z‖)) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ ≤ ‖rieszKernelOne z‖*(B*(Real.exp (a*(‖y‖+1))*Real.exp (-a*‖z‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hB) (norm_nonneg _)
      _ = g z := by dsimp only [g,K]; ring
  · exact hg
  · filter_upwards [] with z
    have hc : Continuous (fun x : Spatial.EuclideanSpace3 => rieszKernelOne z*ρ (x-z)) :=
      continuous_const.mul (hρ.comp (continuous_id.sub continuous_const))
    exact hc.tendsto y

end Spatial.Analysis
