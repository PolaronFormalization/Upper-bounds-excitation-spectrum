module
public import StrongCoupling.Spatial.Analysis.FourierIntegralCompatibility
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Topology.Homeomorph.Lemmas
public import ExcitationUpperBound.Analysis.SmoothConvolution

/-! Vanishing at infinity for the normalized physical integrals, by the
verified Fourier Riemann--Lebesgue theorem and the exact frequency scaling. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology FourierTransform InnerProductSpace
namespace Spatial.Analysis

lemma physicalFourierIntegral_eq_scaled_fourier (f : Spatial.EuclideanSpace3 → ℂ)
    (k : Spatial.EuclideanSpace3) :
    physicalFourierIntegral f k = (dilationAmplitude (2 * Real.pi) : ℂ) •
      (𝓕 f) ((2 * Real.pi)⁻¹ • k) := by
  rw [Real.fourier_eq', physicalFourierIntegral]
  apply congrArg (fun z : ℂ => (dilationAmplitude (2 * Real.pi) : ℂ) • z)
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    have he : -2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • k⟫_ℝ = -⟪x, k⟫_ℝ := by
      rw [inner_smul_right]
      field_simp
    change physicalPhase k x • f x =
      Complex.exp ((↑(-2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • k⟫_ℝ) : ℂ) * Complex.I) • f x
    rw [he]
    rfl)

lemma physicalFourierIntegral_tendsto_zero (f : Spatial.EuclideanSpace3 → ℂ) :
    Tendsto (physicalFourierIntegral f) (cocompact Spatial.EuclideanSpace3) (𝓝 0) := by
  have hF : Tendsto (𝓕 f) (cocompact Spatial.EuclideanSpace3) (𝓝 (0 : ℂ)) :=
    tendsto_integral_exp_inner_smul_cocompact f
  have hs : Tendsto (fun k : Spatial.EuclideanSpace3 => (2 * Real.pi)⁻¹ • k)
      (cocompact Spatial.EuclideanSpace3) (cocompact Spatial.EuclideanSpace3) :=
    (Homeomorph.smulOfNeZero ((2 * Real.pi)⁻¹)
      (inv_ne_zero physicalFourierScale_pos.ne') :
        Spatial.EuclideanSpace3 ≃ₜ Spatial.EuclideanSpace3).map_cocompact.le
  simpa only [Function.comp_def, ← physicalFourierIntegral_eq_scaled_fourier, smul_zero] using
    (hF.comp hs).const_smul (dilationAmplitude (2 * Real.pi) : ℂ)

lemma physicalFourierInvIntegral_tendsto_zero (f : Spatial.EuclideanSpace3 → ℂ) :
    Tendsto (physicalFourierInvIntegral f) (cocompact Spatial.EuclideanSpace3) (𝓝 0) := by
  have hn : Tendsto (fun x : Spatial.EuclideanSpace3 => -x)
      (cocompact Spatial.EuclideanSpace3) (cocompact Spatial.EuclideanSpace3) :=
    (Homeomorph.neg Spatial.EuclideanSpace3).map_cocompact.le
  exact (physicalFourierIntegral_tendsto_zero f).comp hn

/-- Ordinary inverse integrals of L1 functions are continuous and vanish at infinity. -/
theorem physicalFourierInvIntegral_continuous_vanishes (f : Spatial.EuclideanSpace3 → ℂ)
    (hf : Integrable f volume) :
    Continuous (physicalFourierInvIntegral f) ∧
      Tendsto (physicalFourierInvIntegral f) (cocompact Spatial.EuclideanSpace3) (𝓝 0) :=
  ⟨(physicalFourierIntegral_continuous f hf).comp continuous_neg,
    physicalFourierInvIntegral_tendsto_zero f⟩

end Spatial.Analysis
