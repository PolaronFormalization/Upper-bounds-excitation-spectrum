import ExcitationUpperBound.Analysis.Translation.SpatialHeatKernel
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Group.Integral

/-! The actual positive-time convolution semigroup in `lem:v5-lib-gaussian`.
The complete-square identity and the normalization use the already fixed
spatial heat kernel, actual E3 norm, and its established mass one. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace Convolution

namespace Spatial.Analysis

/-- The vector complete-square identity with the source's center and variance. -/
lemma spatialHeatKernel_complete_square {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x y : Spatial.EuclideanSpace3) :
    ‖x - y‖ ^ 2 / (4 * t) + ‖y‖ ^ 2 / (4 * s) =
      ‖x‖ ^ 2 / (4 * (t + s)) +
        ‖y - (s / (t + s)) • x‖ ^ 2 / (4 * (t * s / (t + s))) := by
  simp only [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, real_inner_comm y x]
  field_simp [ht.ne', hs.ne', (add_pos ht hs).ne']
  <;> ring

private lemma spatialHeatKernel_normalization_product {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) :
    (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) *
        (4 * Real.pi * s) ^ (-(3 : ℝ) / 2) =
      (4 * Real.pi * (t + s)) ^ (-(3 : ℝ) / 2) *
        (4 * Real.pi * (t * s / (t + s))) ^ (-(3 : ℝ) / 2) := by
  have hA : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hm : 0 < t * s / (t + s) := div_pos (mul_pos ht hs) (add_pos ht hs)
  rw [← Real.mul_rpow (mul_pos hA ht).le (mul_pos hA hs).le,
    ← Real.mul_rpow (mul_pos hA (add_pos ht hs)).le (mul_pos hA hm).le]
  congr 1
  field_simp [(add_pos ht hs).ne']
  <;> ring

/-- The exact factorization into two already normalized heat kernels. -/
theorem spatialHeatKernel_product {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x y : Spatial.EuclideanSpace3) :
    spatialHeatKernel t (x - y) * spatialHeatKernel s y =
      spatialHeatKernel (t + s) x *
        spatialHeatKernel (t * s / (t + s)) (y - (s / (t + s)) • x) := by
  unfold spatialHeatKernel
  calc
    _ = ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2) *
        (4 * Real.pi * s) ^ (-(3 : ℝ) / 2)) *
        Real.exp (-(‖x - y‖ ^ 2 / (4 * t) + ‖y‖ ^ 2 / (4 * s))) := by
      rw [neg_add, Real.exp_add]
      simp only [neg_div]
      ring
    _ = ((4 * Real.pi * (t + s)) ^ (-(3 : ℝ) / 2) *
        (4 * Real.pi * (t * s / (t + s))) ^ (-(3 : ℝ) / 2)) *
        Real.exp (-(‖x‖ ^ 2 / (4 * (t + s)) +
          ‖y - (s / (t + s)) • x‖ ^ 2 / (4 * (t * s / (t + s))))) := by
      rw [spatialHeatKernel_normalization_product ht hs, spatialHeatKernel_complete_square ht hs]
    _ = _ := by
      rw [neg_add, Real.exp_add]
      simp only [neg_div]
      ring

lemma spatialHeatKernel_product_integrable {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x : Spatial.EuclideanSpace3) :
    Integrable (fun y => spatialHeatKernel t (x - y) * spatialHeatKernel s y) volume := by
  have hm : 0 < t * s / (t + s) := div_pos (mul_pos ht hs) (add_pos ht hs)
  have htranslate :=
    (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3)
      ((s / (t + s)) • x)).integrable_comp_of_integrable (spatialHeatKernel_integrable hm)
  change Integrable (fun y : Spatial.EuclideanSpace3 =>
    spatialHeatKernel (t * s / (t + s)) (y - (s / (t + s)) • x)) volume at htranslate
  simp_rw [spatialHeatKernel_product ht hs]
  exact htranslate.const_mul _

/-- The ordinary convolution integral, with absolute integrability proved above. -/
theorem integral_spatialHeatKernel_product {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x : Spatial.EuclideanSpace3) :
    (∫ y, spatialHeatKernel t (x - y) * spatialHeatKernel s y) = spatialHeatKernel (t + s) x := by
  have hm : 0 < t * s / (t + s) := div_pos (mul_pos ht hs) (add_pos ht hs)
  simp_rw [spatialHeatKernel_product ht hs]
  rw [integral_const_mul]
  have htranslation : (∫ y : Spatial.EuclideanSpace3,
      spatialHeatKernel (t * s / (t + s)) (y - (s / (t + s)) • x)) =
      ∫ y : Spatial.EuclideanSpace3, spatialHeatKernel (t * s / (t + s)) y := by
    simpa only [sub_eq_add_neg] using
      integral_add_right_eq_self (spatialHeatKernel (t * s / (t + s))) (-((s / (t + s)) • x))
  rw [htranslation, spatialHeatKernel_integral hm, mul_one]

/-- The same statement for Mathlib's actual bilinear convolution operation. -/
theorem convolution_spatialHeatKernel {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x : Spatial.EuclideanSpace3) :
    (spatialHeatKernel t ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] spatialHeatKernel s) x =
      spatialHeatKernel (t + s) x := by
  change (∫ y, spatialHeatKernel t y * spatialHeatKernel s (x - y)) = _
  simp_rw [mul_comm (spatialHeatKernel t _) (spatialHeatKernel s _)]
  rw [integral_spatialHeatKernel_product hs ht, add_comm s t]

end Spatial.Analysis
