import ExcitationUpperBound.Analysis.Riesz.RieszHeatMixture
import ExcitationUpperBound.Analysis.Coherent.PositiveTimeHalfPowerIntegral

/-! The actual off-origin Riesz convolution v*v=w, including absolute ordinary
integrability. No finite convolution value at the singular origin is asserted. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Convolution
namespace Spatial.Analysis

private lemma rieszHeat_prefactor_cancel :
    ENNReal.ofReal (1 / Real.sqrt Real.pi) ^ (2 : ℕ) * ENNReal.ofReal Real.pi = 1 := by
  have he : (1 / Real.sqrt Real.pi) ^ 2 * Real.pi = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt Real.pi_pos.le]
    field_simp [Real.pi_ne_zero]
  rw [← ENNReal.ofReal_pow (by positivity) 2,
    ← ENNReal.ofReal_mul (sq_nonneg _), he, ENNReal.ofReal_one]

/-- Exact extended convolution away from the origin, before any ordinary Fubini claim. -/
theorem lintegral_rieszKernelOne_product {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) :
    (∫⁻ y, ENNReal.ofReal (rieszKernelOne (x - y)) * ENNReal.ofReal (rieszKernelOne y)) =
      ENNReal.ofReal (rieszKernelTwo x) := by
  have hm : Measurable (fun t : ℝ => (t, x)) := measurable_id.prodMk measurable_const
  have hh : Measurable (fun t : ℝ => spatialHeatKernel t x) := by
    simpa only [Function.comp_def] using measurable_spatialHeatKernel_joint.comp hm
  have hF : Measurable (fun t : ℝ => ENNReal.ofReal (spatialHeatKernel t x)) := by
    simpa only [Function.comp_def] using ENNReal.measurable_ofReal.comp hh
  rw [lintegral_rieszKernelOne_product_eq_heat_mixture,
    lintegral_positiveTime_halfPower_sum
      (fun t : ℝ => ENNReal.ofReal (spatialHeatKernel t x)) hF,
    ← mul_assoc, rieszHeat_prefactor_cancel, one_mul,
    ← ofReal_rieszKernelTwo_eq_heat hx]

private lemma measurable_rieszProduct (x : Spatial.EuclideanSpace3) :
    Measurable (fun y => ENNReal.ofReal (rieszKernelOne (x - y)) *
      ENNReal.ofReal (rieszKernelOne y)) := by
  have hs : Measurable (fun y : Spatial.EuclideanSpace3 => x - y) :=
    measurable_const.sub measurable_id
  have h₁ := ENNReal.measurable_ofReal.comp (measurable_rieszKernelOne.comp hs)
  have h₂ := ENNReal.measurable_ofReal.comp measurable_rieszKernelOne
  simpa only [Function.comp_def, Pi.mul_def] using h₁.mul h₂

private lemma toReal_rieszProduct (x y : Spatial.EuclideanSpace3) :
    (ENNReal.ofReal (rieszKernelOne (x - y)) * ENNReal.ofReal (rieszKernelOne y)).toReal =
      rieszKernelOne (x - y) * rieszKernelOne y := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (rieszKernelOne_nonneg _),
    ENNReal.toReal_ofReal (rieszKernelOne_nonneg _)]

/-- Absolute ordinary integrability follows from the finite extended convolution. -/
theorem integrable_rieszKernelOne_product {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) :
    Integrable (fun y => rieszKernelOne (x - y) * rieszKernelOne y) volume := by
  have hi := integrable_toReal_of_lintegral_ne_top
    (measurable_rieszProduct x).aemeasurable
    (show (∫⁻ y, ENNReal.ofReal (rieszKernelOne (x - y)) *
      ENNReal.ofReal (rieszKernelOne y)) ≠ ⊤ by
      rw [lintegral_rieszKernelOne_product hx]
      exact ENNReal.ofReal_ne_top)
  simpa only [toReal_rieszProduct] using hi

/-- The actual ordinary source identity v*v=w, with all constants retained. -/
theorem integral_rieszKernelOne_product {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) :
    (∫ y, rieszKernelOne (x - y) * rieszKernelOne y) = rieszKernelTwo x := by
  have ht : ∀ᵐ y : Spatial.EuclideanSpace3 ∂volume,
      ENNReal.ofReal (rieszKernelOne (x - y)) * ENNReal.ofReal (rieszKernelOne y) < ⊤ :=
    Eventually.of_forall (fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have he := integral_toReal (measurable_rieszProduct x).aemeasurable ht
  simpa only [toReal_rieszProduct, lintegral_rieszKernelOne_product hx,
    ENNReal.toReal_ofReal (rieszKernelTwo_nonneg x)] using he

/-- Agreement with Mathlib's actual bilinear convolution, rather than a new operator. -/
theorem convolution_rieszKernelOne {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) :
    (rieszKernelOne ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] rieszKernelOne) x = rieszKernelTwo x := by
  change (∫ y, rieszKernelOne y * rieszKernelOne (x - y)) = _
  simpa only [mul_comm] using integral_rieszKernelOne_product hx

end Spatial.Analysis
