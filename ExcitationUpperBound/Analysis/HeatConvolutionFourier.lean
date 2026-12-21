import ExcitationUpperBound.Analysis.Translation.SpatialHeatKernelFourier
import Mathlib.Analysis.Fourier.Convolution
import ExcitationUpperBound.Fiber.PhysicalFourierDecay

/-! The heat convolution multiplier in the existing physical Fourier convention.
The proof reuses the ordinary convolution Fourier theorem and the exact Gaussian
integral; no singular multiplier or pointwise assertion for an arbitrary L² class occurs. -/
noncomputable section
open MeasureTheory
open scoped FourierTransform Convolution InnerProductSpace
namespace Spatial.Analysis

/-- Multiplicative notation for the already verified physical Fourier scaling. -/
lemma physicalFourierIntegral_eq_amplitude_mul_fourier (f : Spatial.EuclideanSpace3 → ℂ)
    (p : Spatial.EuclideanSpace3) :
    physicalFourierIntegral f p = (dilationAmplitude (2 * Real.pi) : ℂ) *
      𝓕 f ((2 * Real.pi)⁻¹ • p) := by
  simpa only [smul_eq_mul] using physicalFourierIntegral_eq_scaled_fourier f p

private lemma physicalAmplitude_ne_zero : (dilationAmplitude (2 * Real.pi) : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  exact (Real.rpow_pos_of_pos physicalFourierScale_pos _).ne'

/-- The normalized Gaussian identity at the frequency used by the actual physical transform. -/
lemma fourier_spatialHeatKernel_scaled {t : ℝ} (ht : 0 < t)
    (p : Spatial.EuclideanSpace3) :
    𝓕 (fun x : Spatial.EuclideanSpace3 => (spatialHeatKernel t x : ℂ))
      ((2 * Real.pi)⁻¹ • p) = (Real.exp (-t * ‖p‖ ^ 2) : ℂ) := by
  apply mul_left_cancel₀ physicalAmplitude_ne_zero
  rw [← physicalFourierIntegral_eq_amplitude_mul_fourier]
  exact physicalFourierIntegral_spatialHeatKernel ht p

/-- Actual positive-time heat convolution multiplies the ordinary physical Fourier
integral by exactly `exp(-t|p|²)`: its Gaussian amplitude cancels the convolution factor. -/
theorem physicalFourierIntegral_heat_convolution {t : ℝ} (ht : 0 < t)
    {f : Spatial.EuclideanSpace3 → ℂ} (hf : Integrable f volume)
    (p : Spatial.EuclideanSpace3) :
    physicalFourierIntegral
      ((fun x : Spatial.EuclideanSpace3 => (spatialHeatKernel t x : ℂ))
        ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) p =
      (Real.exp (-t * ‖p‖ ^ 2) : ℂ) * physicalFourierIntegral f p := by
  have hh : Integrable (fun x : Spatial.EuclideanSpace3 => (spatialHeatKernel t x : ℂ)) volume :=
    (spatialHeatKernel_integrable ht).ofReal
  rw [physicalFourierIntegral_eq_amplitude_mul_fourier, Real.fourier_mul_convolution_eq hh hf,
    fourier_spatialHeatKernel_scaled ht p, physicalFourierIntegral_eq_amplitude_mul_fourier]
  ring

/-- The ordinary convolution appearing in the multiplier identity is genuinely integrable. -/
lemma integrable_heat_convolution {t : ℝ} (ht : 0 < t)
    {f : Spatial.EuclideanSpace3 → ℂ} (hf : Integrable f volume) :
    Integrable ((fun x : Spatial.EuclideanSpace3 => (spatialHeatKernel t x : ℂ))
      ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) volume := by
  have hh : Integrable (fun x : Spatial.EuclideanSpace3 => (spatialHeatKernel t x : ℂ))
      (volume : Measure Spatial.EuclideanSpace3) := (spatialHeatKernel_integrable ht).ofReal
  exact Integrable.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) hh hf

end Spatial.Analysis
