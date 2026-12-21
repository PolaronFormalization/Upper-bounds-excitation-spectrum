import ExcitationUpperBound.Analysis.Potential.YukawaInverse
import StrongCoupling.Spatial.Analysis.PhysicalFourierRepresentation
import ExcitationUpperBound.Analysis.NullSetRepresentatives

/-! Identifying the ordinary inverse integral of the resolvent symbol with
its already verified Yukawa convolution. Integrability is supplied by the
Coulomb frequency estimates at the application. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

theorem physicalFourierInvIntegral_yukawa (μ : ℝ) (hμ : 0 < μ)
    (ρ : Spatial.EuclideanSpace3 → ℂ) (h1 : Integrable ρ volume)
    (h2 : MemLp ρ 2 volume)
    (hw1 : Integrable (fun k => (‖k‖ ^ 2 + μ)⁻¹ • physicalFourierIntegral ρ k) volume) :
    physicalFourierInvIntegral (fun k => (‖k‖ ^ 2 + μ)⁻¹ • physicalFourierIntegral ρ k) =
      yukawaConvolution μ ρ := by
  let f := h2.toLp ρ
  let y := yukawaInverse μ hμ f
  let w := fun k : Spatial.EuclideanSpace3 => (‖k‖ ^ 2 + μ)⁻¹ • physicalFourierIntegral ρ k
  have hf : physicalFourierUnitary y =ᵐ[volume] w := by
    filter_upwards [yukawaInverse_fourier_ae μ hμ f,
      physicalFourierIntegral_compat ρ h1 h2] with k hy hρ
    change physicalFourierUnitary y k = w k
    rw [hy]
    change (((‖k‖ ^ 2 + μ)⁻¹ : ℝ) : ℂ) * physicalFourierUnitary f k =
      (‖k‖ ^ 2 + μ)⁻¹ • physicalFourierIntegral ρ k
    rw [hρ]
    exact Complex.real_smul.symm
  have hw2 : MemLp w 2 volume := (memLp_congr_ae hf).mp (Lp.memLp (physicalFourierUnitary y))
  have hclass : hw2.toLp w = physicalFourierUnitary y :=
    Lp.ext (hw2.coeFn_toLp.trans hf.symm)
  have hi : physicalFourierInvIntegral w =ᵐ[volume] y := by
    have h := physicalFourierInvIntegral_compat w hw1 hw2
    simpa only [hclass, LinearIsometryEquiv.symm_apply_apply] using h
  have hyraw (x : Spatial.EuclideanSpace3) : yukawaConvolution μ f x = yukawaConvolution μ ρ x := by
    apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with z hz
    exact congrArg (fun a : ℂ => (yukawaKernel μ (x-z) : ℂ) * a) hz
  have hiy : physicalFourierInvIntegral w =ᵐ[volume] yukawaConvolution μ ρ := by
    exact hi.trans ((yukawaInverse_ae_integral μ hμ f).trans
      (Eventually.of_forall hyraw))
  exact continuous_eq_of_ae_eq_volume (physicalFourierInvIntegral_continuous w hw1)
    (continuous_yukawaConvolution hμ h2) hiy

end Spatial.Analysis
