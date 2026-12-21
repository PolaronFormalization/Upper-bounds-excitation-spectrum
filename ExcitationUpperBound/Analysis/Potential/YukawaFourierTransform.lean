import ExcitationUpperBound.Analysis.Potential.YukawaRadialFourier
import ExcitationUpperBound.Analysis.HeatConvolutionFourier
import StrongCoupling.Spatial.Analysis.FourierIntegralCompatibility

/-! The exact Yukawa Fourier transform, including zero frequency and the
canonical L² class. The ordinary convolution multiplier is consequently the
actual reciprocal elliptic symbol. -/
noncomputable section
open MeasureTheory Filter
open scoped FourierTransform Convolution
namespace Spatial.Analysis

theorem physicalFourierIntegral_yukawaKernel {μ : ℝ} (hμ : 0 < μ)
    (k : Spatial.EuclideanSpace3) :
    physicalFourierIntegral (fun x => (yukawaKernel μ x : ℂ)) k =
      (dilationAmplitude (2 * Real.pi) : ℂ) * (((‖k‖ ^ 2 + μ)⁻¹ : ℝ) : ℂ) := by
  by_cases hk : k = 0
  · subst k
    unfold physicalFourierIntegral
    have hp (x : Spatial.EuclideanSpace3) : physicalPhase 0 x = 1 := by
      simp [physicalPhase]
    simp_rw [hp, one_smul]
    rw [integral_complex_ofReal, integral_yukawaKernel hμ]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, smul_eq_mul]
  · rw [physicalFourierIntegral_yukawa_eq_axis]
    unfold physicalFourierIntegral
    simp only [smul_eq_mul]
    rw [integral_yukawa_phase_axis hμ (norm_pos_iff.mpr hk)]

private lemma yukawaFourierAmplitude_ne_zero :
    (dilationAmplitude (2 * Real.pi) : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  exact (Real.rpow_pos_of_pos physicalFourierScale_pos _).ne'

lemma fourier_yukawaKernel_scaled {μ : ℝ} (hμ : 0 < μ)
    (k : Spatial.EuclideanSpace3) :
    𝓕 (fun x => (yukawaKernel μ x : ℂ)) ((2 * Real.pi)⁻¹ • k) =
      (((‖k‖ ^ 2 + μ)⁻¹ : ℝ) : ℂ) := by
  apply mul_left_cancel₀ yukawaFourierAmplitude_ne_zero
  rw [← physicalFourierIntegral_eq_amplitude_mul_fourier]
  exact physicalFourierIntegral_yukawaKernel hμ k

lemma yukawaKernel_complex_memLp_two {μ : ℝ} (hμ : 0 < μ) :
    MemLp (fun x => (yukawaKernel μ x : ℂ)) 2
      (volume : Measure Spatial.EuclideanSpace3) :=
  (yukawaKernel_memLp_two hμ).ofReal

theorem physicalFourierUnitary_yukawaKernel_ae {μ : ℝ} (hμ : 0 < μ) :
    physicalFourierUnitary ((yukawaKernel_complex_memLp_two hμ).toLp
      (fun x => (yukawaKernel μ x : ℂ))) =ᵐ[volume]
      (fun k => (dilationAmplitude (2 * Real.pi) : ℂ) *
        (((‖k‖ ^ 2 + μ)⁻¹ : ℝ) : ℂ)) := by
  have hc := physicalFourierIntegral_compat
    (fun x => (yukawaKernel μ x : ℂ)) (yukawaKernel_integrable hμ).ofReal
    (yukawaKernel_complex_memLp_two hμ)
  filter_upwards [hc] with k hk
  exact hk.symm.trans (physicalFourierIntegral_yukawaKernel hμ k)

theorem physicalFourierIntegral_yukawa_convolution {μ : ℝ} (hμ : 0 < μ)
    {f : Spatial.EuclideanSpace3 → ℂ} (hf : Integrable f volume)
    (k : Spatial.EuclideanSpace3) :
    physicalFourierIntegral
      ((fun x => (yukawaKernel μ x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) k =
      (((‖k‖ ^ 2 + μ)⁻¹ : ℝ) : ℂ) * physicalFourierIntegral f k := by
  have hh : Integrable (fun x => (yukawaKernel μ x : ℂ)) volume :=
    (yukawaKernel_integrable hμ).ofReal
  rw [physicalFourierIntegral_eq_amplitude_mul_fourier, Real.fourier_mul_convolution_eq hh hf,
    fourier_yukawaKernel_scaled hμ k, physicalFourierIntegral_eq_amplitude_mul_fourier]
  ring

end Spatial.Analysis
