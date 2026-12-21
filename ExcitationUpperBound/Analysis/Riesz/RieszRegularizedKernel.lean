import ExcitationUpperBound.Analysis.Riesz.RieszRegularizedSmooth
import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordLocalCongruence
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Spatial.Analysis

theorem rieszRegularizedKernel_eventually_eq (δ : ℝ) (hδ : 0 < δ) (x : Spatial.EuclideanSpace3)
    (hx : 2*δ < ‖x‖) : rieszRegularizedKernel δ =ᶠ[𝓝 x] rieszKernelOne := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz
  rw [rieszRegularizedKernel,spatialCutoff_eq_zero hδ hz.le,sub_zero,one_mul]

theorem rieszRegularizedKernel_word_eq (δ : ℝ) (hδ : 0 < δ) (w : List (Fin 3))
    (x : Spatial.EuclideanSpace3) (hx : 2*δ < ‖x‖) :
    coordinateWordDerivative w (rieszRegularizedKernel δ) x=coordinateWordDerivative w rieszKernelOne x :=
  coordinateWordDerivative_congr_of_eventuallyEq (rieszRegularizedKernel_eventually_eq δ hδ x hx) w

end Spatial.Analysis
