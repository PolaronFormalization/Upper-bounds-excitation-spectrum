import ExcitationUpperBound.Analysis.Translation.SpatialHeatTimeIntegrals
import ExcitationUpperBound.Analysis.Radial.RadialPowerIntegrals
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The two actual source-normalized Riesz kernels and their positive-time heat
representations. Their convolution and Fourier multiplier are separate obligations. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace Spatial.Analysis

/-- The order-one kernel `v`, with its totalized value zero at the origin. -/
def rieszKernelOne (x : Spatial.EuclideanSpace3) : ℝ :=
  1 / (2 * Real.pi ^ 2 * ‖x‖ ^ 2)

/-- The order-two Coulomb kernel `w`, with the exact factor `1/(4π)`. -/
def rieszKernelTwo (x : Spatial.EuclideanSpace3) : ℝ :=
  1 / (4 * Real.pi * ‖x‖)

@[simp] lemma rieszKernelOne_zero : rieszKernelOne 0 = 0 := by simp [rieszKernelOne]
@[simp] lemma rieszKernelTwo_zero : rieszKernelTwo 0 = 0 := by simp [rieszKernelTwo]

lemma rieszKernelOne_nonneg (x : Spatial.EuclideanSpace3) : 0 ≤ rieszKernelOne x := by
  unfold rieszKernelOne
  positivity

lemma rieszKernelTwo_nonneg (x : Spatial.EuclideanSpace3) : 0 ≤ rieszKernelTwo x := by
  unfold rieszKernelTwo
  positivity

lemma rieszKernelOne_pos {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) :
    0 < rieszKernelOne x := by
  unfold rieszKernelOne
  have hn := norm_pos_iff.mpr hx
  positivity

lemma rieszKernelTwo_pos {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) :
    0 < rieszKernelTwo x := by
  unfold rieszKernelTwo
  have hn := norm_pos_iff.mpr hx
  positivity

lemma measurable_rieszKernelOne : Measurable rieszKernelOne :=
  measurable_const.div (measurable_const.mul (measurable_norm.pow_const (2 : ℕ)))

lemma measurable_rieszKernelTwo : Measurable rieszKernelTwo :=
  measurable_const.div (measurable_const.mul measurable_norm)

/-- Exact ordinary heat representation of `v` away from its singular point. -/
theorem rieszKernelOne_eq_heat {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) :
    rieszKernelOne x = (1 / Real.sqrt Real.pi) *
      (∫ t in Ioi (0 : ℝ), t ^ (-(1 : ℝ) / 2) * spatialHeatKernel t x) :=
  (integral_spatialHeatKernel_weighted_time hx).symm

/-- Exact ordinary heat representation of `w` away from its singular point. -/
theorem rieszKernelTwo_eq_heat {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) :
    rieszKernelTwo x = ∫ t in Ioi (0 : ℝ), spatialHeatKernel t x :=
  (integral_spatialHeatKernel_time hx).symm

/-- The positive extended-integral form is suitable for Tonelli without a prior
spatial integrability assertion. The exceptional origin is explicitly excluded. -/
theorem ofReal_rieszKernelOne_eq_heat {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) :
    ENNReal.ofReal (rieszKernelOne x) = ENNReal.ofReal (1 / Real.sqrt Real.pi) *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
        (t ^ (-(1 : ℝ) / 2) * spatialHeatKernel t x) := by
  rw [rieszKernelOne_eq_heat hx, ENNReal.ofReal_mul (by positivity)]
  congr 1
  apply ofReal_integral_eq_lintegral_ofReal (spatialHeatKernel_weighted_time_integrable hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg (Real.rpow_nonneg ht.le _) (spatialHeatKernel_nonneg ht x)

theorem ofReal_rieszKernelTwo_eq_heat {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) :
    ENNReal.ofReal (rieszKernelTwo x) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (spatialHeatKernel t x) := by
  rw [rieszKernelTwo_eq_heat hx]
  apply ofReal_integral_eq_lintegral_ofReal (spatialHeatKernel_time_integrable hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact spatialHeatKernel_nonneg ht x

lemma rieszKernelOne_eq_radial_power : rieszKernelOne =
    fun x : Spatial.EuclideanSpace3 => (2 * Real.pi ^ 2)⁻¹ * ‖x‖ ^ (-(2 : ℝ)) := by
  funext x
  have hp : ‖x‖ ^ (-(2 : ℝ)) = (‖x‖ ^ 2)⁻¹ := by norm_num
  rw [hp]
  simp only [rieszKernelOne, one_div, mul_inv_rev]
  ring

lemma rieszKernelTwo_eq_radial_power : rieszKernelTwo =
    fun x : Spatial.EuclideanSpace3 => (4 * Real.pi)⁻¹ * ‖x‖ ^ (-(1 : ℝ)) := by
  funext x
  rw [Real.rpow_neg_one]
  simp only [rieszKernelTwo, one_div, mul_inv_rev]
  ring

lemma integrableOn_ball_rieszKernelOne (R : ℝ) (hR : 0 < R) :
    IntegrableOn rieszKernelOne (ball 0 R) volume := by
  obtain ⟨_, _, hi⟩ := interior_power_integrable_bound 2 (by norm_num) (by norm_num)
  rw [rieszKernelOne_eq_radial_power]
  exact ((hi R hR).1).const_mul _

lemma integrableOn_ball_rieszKernelTwo (R : ℝ) (hR : 0 < R) :
    IntegrableOn rieszKernelTwo (ball 0 R) volume := by
  obtain ⟨_, _, hi⟩ := interior_power_integrable_bound 1 (by norm_num) (by norm_num)
  rw [rieszKernelTwo_eq_radial_power]
  exact ((hi R hR).1).const_mul _

/-- These kernels are genuinely locally integrable functions on the original volume. -/
theorem locallyIntegrable_rieszKernelOne : LocallyIntegrable rieszKernelOne volume := by
  intro x
  refine ⟨ball 0 (‖x‖ + 1), isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (lt_add_one _)), ?_⟩
  exact integrableOn_ball_rieszKernelOne _ (by positivity)

theorem locallyIntegrable_rieszKernelTwo : LocallyIntegrable rieszKernelTwo volume := by
  intro x
  refine ⟨ball 0 (‖x‖ + 1), isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (lt_add_one _)), ?_⟩
  exact integrableOn_ball_rieszKernelTwo _ (by positivity)

end Spatial.Analysis
