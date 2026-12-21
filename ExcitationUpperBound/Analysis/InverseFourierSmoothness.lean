module
public import ExcitationUpperBound.Fiber.PhysicalFourierDecay
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Classical smoothness of the actual positive-phase inverse integral from
integrable frequency moments, with the fixed physical scaling. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ContDiff FourierTransform
namespace Spatial.Analysis

/-- Integrable moments through order n give a C^n inverse representative.
The assertion is about the actual ordinary integral, not pointwise inversion of L2. -/
theorem physicalFourierInvIntegral_contDiff (n : ℕ) (f : Spatial.EuclideanSpace3 → ℂ)
    (hf : ∀ j : ℕ, j ≤ n → Integrable (fun k => ‖k‖ ^ j * ‖f k‖) volume) :
    ContDiff ℝ n (physicalFourierInvIntegral f) := by
  have hF : ContDiff ℝ n (𝓕 f) :=
    Real.contDiff_fourier (N := (n : ℕ∞)) (fun j hj => hf j (by exact_mod_cast hj))
  have hfreq : ContDiff ℝ n
      (fun x : Spatial.EuclideanSpace3 => (2 * Real.pi)⁻¹ • (-x)) := by fun_prop
  have he : physicalFourierInvIntegral f =
      (fun x => (dilationAmplitude (2 * Real.pi) : ℂ) •
        (𝓕 f) ((2 * Real.pi)⁻¹ • (-x))) := by
    funext x
    exact physicalFourierIntegral_eq_scaled_fourier f (-x)
  rw [he]
  exact (hF.comp hfreq).const_smul (dilationAmplitude (2 * Real.pi) : ℂ)

end Spatial.Analysis
