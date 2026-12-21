import ExcitationUpperBound.Analysis.Riesz.RieszKernelPuncturedSmoothness
import ExcitationUpperBound.Analysis.TestFunctionScaling
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Spatial.Analysis

def rieszRegularizedKernel (δ : ℝ) (x : Spatial.EuclideanSpace3) : ℝ :=
  (1-spatialCutoff δ x)*rieszKernelOne x

theorem rieszRegularizedKernel_zero (δ : ℝ) (hδ : 0 < δ) (x : Spatial.EuclideanSpace3)
    (hx : ‖x‖ ≤ δ) : rieszRegularizedKernel δ x=0 := by
  rw [rieszRegularizedKernel,spatialCutoff_eq_one hδ hx,sub_self,zero_mul]

theorem rieszRegularizedKernel_contDiff (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (rieszRegularizedKernel δ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  change ContDiffAt ℝ ∞ (fun z : Spatial.EuclideanSpace3 => (1-spatialCutoff δ z)*rieszKernelOne z) x
  by_cases hx : x=0
  · subst x
    have hc : ContDiffAt ℝ ∞ (fun _ : Spatial.EuclideanSpace3 => (0:ℝ)) 0 := contDiffAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : Spatial.EuclideanSpace3) hδ] with z hz
    have hzn : ‖z‖ < δ := by simpa only [Metric.mem_ball,dist_zero_right] using hz
    rw [spatialCutoff_eq_one hδ hzn.le,sub_self,zero_mul]
  · have hs : ({0}ᶜ : Set Spatial.EuclideanSpace3) ∈ 𝓝 x :=
      isClosed_singleton.isOpen_compl.mem_nhds hx
    have hl : ContDiffAt ℝ ∞ (fun z : Spatial.EuclideanSpace3 => 1-spatialCutoff δ z) x :=
      (contDiff_const.sub (spatialCutoff_contDiff δ)).contDiffAt
    have hr : ContDiffAt ℝ ∞ rieszKernelOne x := rieszKernelOne_contDiffOn_punctured.contDiffAt hs
    exact hl.mul hr

end Spatial.Analysis
