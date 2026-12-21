import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The exact pi coefficient in the positive-time half-power convolution. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Spatial.Analysis

private lemma complex_beta_half_half : Complex.betaIntegral (1 / 2) (1 / 2) = (Real.pi : ℂ) := by
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num)]
  rw [show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.Gamma_one, div_one]
  simp only [Complex.Gamma_one_half_eq]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← Complex.cpow_add _ _ hp]
  norm_num

private def complexHalfPowerConvolutionIntegrand (a t : ℝ) : ℂ :=
  (t : ℂ) ^ (-(1 : ℂ) / 2) * ((a : ℂ) - t) ^ (-(1 : ℂ) / 2)

def halfPowerConvolutionIntegrand (a t : ℝ) : ℝ :=
  t ^ (-(1 : ℝ) / 2) * (a - t) ^ (-(1 : ℝ) / 2)

private lemma integral_complexHalfPowerConvolution (a : ℝ) (ha : 0 < a) :
    (∫ t in (0 : ℝ)..a, complexHalfPowerConvolutionIntegrand a t) = (Real.pi : ℂ) := by
  have hh := Complex.betaIntegral_scaled (1 / 2) (1 / 2) ha
  have hm : (1 / 2 : ℂ) - 1 = -(1 : ℂ) / 2 := by norm_num
  have hz : (1 / 2 : ℂ) + 1 / 2 - 1 = 0 := by norm_num
  simpa only [hm, hz, Complex.cpow_zero, one_mul, complex_beta_half_half,
    complexHalfPowerConvolutionIntegrand] using hh

private lemma intervalIntegrable_complexHalfPowerConvolution (a : ℝ) (ha : 0 < a) :
    IntervalIntegrable (complexHalfPowerConvolutionIntegrand a) volume 0 a := by
  by_contra hn
  have hzero := intervalIntegral.integral_undef hn
  have hh := integral_complexHalfPowerConvolution a ha
  rw [hzero] at hh
  exact (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hh.symm

private lemma complexHalfPower_eq_ofReal {a t : ℝ} (ht : 0 ≤ t) (hta : t ≤ a) :
    complexHalfPowerConvolutionIntegrand a t = (halfPowerConvolutionIntegrand a t : ℂ) := by
  have h₁ := Complex.ofReal_cpow ht (-(1 : ℝ) / 2)
  have h₂ := Complex.ofReal_cpow (sub_nonneg.mpr hta) (-(1 : ℝ) / 2)
  unfold complexHalfPowerConvolutionIntegrand halfPowerConvolutionIntegrand
  rw [Complex.ofReal_mul]
  simpa only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_ofNat] using (congrArg₂ (fun z w : ℂ => z * w) h₁ h₂).symm

/-- The singularities at both endpoints are integrable, on the actual open simplex. -/
theorem integrableOn_halfPowerConvolution (a : ℝ) (ha : 0 < a) :
    IntegrableOn (halfPowerConvolutionIntegrand a) (Ioo 0 a) volume := by
  have hc := ((intervalIntegrable_complexHalfPowerConvolution a ha).1.mono_set
    Ioo_subset_Ioc_self).re
  apply hc.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [complexHalfPower_eq_ofReal ht.1.le ht.2.le]
  change ((halfPowerConvolutionIntegrand a t : ℂ).re) = _
  rfl

/-- The interval length cancels, leaving exactly pi. -/
theorem integral_halfPowerConvolution (a : ℝ) (ha : 0 < a) :
    (∫ t in Ioo (0 : ℝ) a, halfPowerConvolutionIntegrand a t) = Real.pi := by
  have hc : IntegrableOn (complexHalfPowerConvolutionIntegrand a) (Ioo 0 a) volume :=
    (intervalIntegrable_complexHalfPowerConvolution a ha).1.mono_set Ioo_subset_Ioc_self
  have he := integral_complexHalfPowerConvolution a ha
  rw [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo] at he
  have hm := Complex.reCLM.integral_comp_comm hc
  change (∫ t in Ioo (0 : ℝ) a, (complexHalfPowerConvolutionIntegrand a t).re) =
    (∫ t in Ioo (0 : ℝ) a, complexHalfPowerConvolutionIntegrand a t).re at hm
  rw [he, Complex.ofReal_re] at hm
  calc
    _ = ∫ t in Ioo (0 : ℝ) a, (complexHalfPowerConvolutionIntegrand a t).re := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [complexHalfPower_eq_ofReal ht.1.le ht.2.le, Complex.ofReal_re]
    _ = _ := hm

/-- The nonnegative extended integral is the form needed for Tonelli. -/
theorem lintegral_halfPowerConvolution (a : ℝ) (ha : 0 < a) :
    (∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (halfPowerConvolutionIntegrand a t)) =
      ENNReal.ofReal Real.pi := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_halfPowerConvolution a ha) ?_,
    integral_halfPowerConvolution a ha]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)

end Spatial.Analysis
