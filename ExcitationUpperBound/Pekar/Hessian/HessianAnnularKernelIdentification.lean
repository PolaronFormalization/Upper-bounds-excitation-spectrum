import ExcitationUpperBound.Pekar.Hessian.HessianKernelL2
import ExcitationUpperBound.Pekar.Hessian.HessianAnnularKernelAction

/-! Identification of the actual bounded L² kernel operator on the exact
annular Fourier domain, with genuine ordinary representatives. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

theorem hessianMomentumKernelOperator_annular_ae (ψ : E → ℂ)
    (hψ1 : Integrable ψ (volume : Measure E)) (hψ2 : MemLp ψ 2 (volume : Measure E))
    (η : Spatial.OnePhonon) (φ : CompactSchwartzTest) (δ : ℝ) (hδ : 0 < δ)
    (hφ : ∀ k : E, ‖k‖ < δ → φ.val k = 0)
    (hF : physicalFourierUnitary (H := ℂ) η =ᵐ[volume] (φ.val : E → ℂ)) :
    hessianMomentumKernelOperator (hψ2.toLp ψ) (physicalFourierUnitary (H := ℂ) η) =ᵐ[volume]
      (fun p : E => ((Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ : ℝ) •
        physicalFourierIntegral (fun x : E => ψ x * rieszSobolevOperator η x) p) := by
  let ψ₂ : Spatial.OnePhonon := hψ2.toLp ψ
  let etaHat : Spatial.OnePhonon := physicalFourierUnitary (H := ℂ) η
  have hvalue := kernelSectionValue_ae (hessianMomentumKernelClass ψ₂) etaHat
  change hessianMomentumKernelOperator ψ₂ etaHat =ᵐ[volume]
    kernelSection (hessianMomentumKernelClass ψ₂) etaHat at hvalue
  have hsections := kernelSection_congr_ae (hessianMomentumKernelClass_ae ψ₂)
    (Filter.EventuallyEq.rfl : (etaHat : E → ℂ) =ᵐ[volume] (etaHat : E → ℂ))
  have hnum := physicalFourierIntegral_compat ψ hψ1 hψ2
  have hpoint (p : E) : kernelSection (hessianMomentumKernel ψ₂) etaHat p =
      ∫ q : E, hessianAnnularKernelIntegrand ψ η p q := by
    unfold kernelSection
    apply integral_congr_ae
    have hshift := ((volume : Measure E).measurePreserving_sub_left p).quasiMeasurePreserving.ae hnum
    filter_upwards [hshift] with q hq
    rw [hessianMomentumKernel_apply]
    change ((dilationAmplitude (2 * Real.pi) : ℂ) *
      physicalFourierUnitary (H := ℂ) ψ₂ (p - q) /
        ((Real.sqrt (1 + ‖p‖ ^ 2) : ℂ) * (‖q‖ : ℂ))) *
          physicalFourierUnitary (H := ℂ) η q =
      ((dilationAmplitude (2 * Real.pi) : ℂ) * physicalFourierIntegral ψ (p - q) /
        ((Real.sqrt (1 + ‖p‖ ^ 2) : ℂ) * (‖q‖ : ℂ))) *
          physicalFourierUnitary (H := ℂ) η q
    exact congrArg (fun z : ℂ =>
      ((dilationAmplitude (2 * Real.pi) : ℂ) * z /
        ((Real.sqrt (1 + ‖p‖ ^ 2) : ℂ) * (‖q‖ : ℂ))) *
          physicalFourierUnitary (H := ℂ) η q) hq.symm
  have hrep := hvalue.trans hsections
  filter_upwards [hrep] with p hp
  exact hp.trans ((hpoint p).trans
    (hessian_annular_kernel_action ψ hψ1 η φ δ hδ hφ hF p).2.2.symm)

/-- Thus the smoothed Fourier representative is genuinely in the original
L² space on this initial domain, as a consequence of the constructed kernel. -/
theorem memLp_hessian_annular_smoothed_fourier (ψ : E → ℂ)
    (hψ1 : Integrable ψ (volume : Measure E)) (hψ2 : MemLp ψ 2 (volume : Measure E))
    (η : Spatial.OnePhonon) (φ : CompactSchwartzTest) (δ : ℝ) (hδ : 0 < δ)
    (hφ : ∀ k : E, ‖k‖ < δ → φ.val k = 0)
    (hF : physicalFourierUnitary (H := ℂ) η =ᵐ[volume] (φ.val : E → ℂ)) :
    MemLp (fun p : E => ((Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ : ℝ) •
      physicalFourierIntegral (fun x : E => ψ x * rieszSobolevOperator η x) p) 2
        (volume : Measure E) :=
  (Lp.memLp (hessianMomentumKernelOperator (hψ2.toLp ψ) (physicalFourierUnitary (H := ℂ) η))).ae_eq
    (hessianMomentumKernelOperator_annular_ae ψ hψ1 hψ2 η φ δ hδ hφ hF)

end Spatial.Analysis
