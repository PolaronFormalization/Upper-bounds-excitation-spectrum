import StrongCoupling.Spatial.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic

/-! The positive-time spatial heat kernel in `lem:v5-lib-gaussian`.
The exact pinned foundation is
`GaussianFourier.integral_rexp_neg_mul_sq_norm` specialized to
`V = Spatial.EuclideanSpace3`, `b = 1/(4*t)`, and real dimension three.
Real integrability is obtained from
`GaussianFourier.integrable_cexp_neg_mul_sq_norm_add` with `c = 0`, `w = 0`.
Semigroup, Fourier, and time-integral identities are separate obligations. -/
noncomputable section
open MeasureTheory
open scoped ContDiff

namespace Spatial.Analysis

/-- The precise three-dimensional heat kernel prescribed by the source. -/
def spatialHeatKernel (t : ℝ) (x : Spatial.EuclideanSpace3) : ℝ :=
  (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t))

lemma spatialHeatKernel_pos {t : ℝ} (ht : 0 < t) (x : Spatial.EuclideanSpace3) :
    0 < spatialHeatKernel t x := by
  unfold spatialHeatKernel
  apply mul_pos
  · exact Real.rpow_pos_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) ht) _
  · exact Real.exp_pos _

lemma spatialHeatKernel_nonneg {t : ℝ} (ht : 0 < t) (x : Spatial.EuclideanSpace3) :
    0 ≤ spatialHeatKernel t x := (spatialHeatKernel_pos ht x).le

/-- Spatial smoothness also holds for the totalized definition at other times. -/
lemma spatialHeatKernel_contDiff (t : ℝ) : ContDiff ℝ ∞ (spatialHeatKernel t) :=
  contDiff_const.mul (((contDiff_norm_sq ℝ).neg.div_const (4 * t)).exp)

private lemma spatialGaussian_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Spatial.EuclideanSpace3 => Real.exp (-b * ‖x‖ ^ 2)) volume := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := Spatial.EuclideanSpace3) (b := (b : ℂ)) (show 0 < (b : ℂ).re from hb)
    (0 : ℂ) (0 : Spatial.EuclideanSpace3)
  simp only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp] at hc
  have hr := hc.re
  change Integrable (fun x : Spatial.EuclideanSpace3 =>
    (Real.exp (-b * ‖x‖ ^ 2) : ℂ).re) volume at hr
  simpa only [Complex.ofReal_re] using hr

private lemma spatialHeatKernel_gaussian (t : ℝ) :
    spatialHeatKernel t = fun x : Spatial.EuclideanSpace3 =>
      (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) *
        Real.exp (-(1 / (4 * t)) * ‖x‖ ^ 2) := by
  funext x
  unfold spatialHeatKernel
  congr 2
  ring

lemma spatialHeatKernel_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (spatialHeatKernel t) (volume : Measure Spatial.EuclideanSpace3) := by
  rw [spatialHeatKernel_gaussian]
  exact (spatialGaussian_integrable (div_pos zero_lt_one (mul_pos (by norm_num) ht))).const_mul _

/-- The exact source normalization, with the actual three-dimensional spatial volume. -/
theorem spatialHeatKernel_integral {t : ℝ} (ht : 0 < t) :
    (∫ x : Spatial.EuclideanSpace3, spatialHeatKernel t x) = 1 := by
  have hb : 0 < 1 / (4 * t) := div_pos zero_lt_one (mul_pos (by norm_num) ht)
  have hA : 0 < 4 * Real.pi * t := mul_pos (mul_pos (by norm_num) Real.pi_pos) ht
  have hbase : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by
    field_simp [ht.ne']
  have hdim : Module.finrank ℝ Spatial.EuclideanSpace3 = 3 := by
    simp [Spatial.EuclideanSpace3]
  rw [spatialHeatKernel_gaussian, integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb, hdim, hbase,
    ← Real.rpow_add hA]
  norm_num

end Spatial.Analysis
