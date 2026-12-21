import ExcitationUpperBound.Analysis.BandLimitedRieszPairing
import ExcitationUpperBound.Pekar.Functional.Functional
import ExcitationUpperBound.Fock.FourierFieldCompatibility
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem pekarCutoffSmearing_fourier (c Λ : ℝ) (hΛ : 0 < Λ) (x : Spatial.EuclideanSpace3) :
    physicalFourierUnitary (lpTranslation 2 x (physicalInverseNormCutoffSmearing c Λ hΛ))=
      (c:ℂ) • momentumCubeCutoffPacket Λ hΛ x := by
  rw [physicalFourier_lpTranslation_phaseAt,physicalInverseNormCutoffSmearing,
    LinearIsometryEquiv.apply_symm_apply,cutoffFormFactorL2_eq_real_smul_model]
  apply Lp.ext
  filter_upwards [phaseAt_ae ((c:ℂ) • SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ) x,
    Lp.coeFn_smul (c:ℂ) (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ),
    Lp.coeFn_smul (c:ℂ) (momentumCubeCutoffPacket Λ hΛ x),
    momentumCubeCutoffPacket_ae Λ hΛ x,
    SpatialInteraction.Model.cutoffL2_ae 1 Λ (by norm_num) hΛ] with k hp hs ht hk hc
  rw [hp,ht,Pi.smul_apply,hk,hs,Pi.smul_apply,hc]
  change physicalPhase k x*((c:ℂ)*(SpatialInteraction.Model.cutoff 1 Λ k:ℂ))=
    (c:ℂ)*(physicalPhase k x*(SpatialInteraction.Model.cutoff 1 Λ k:ℂ))
  ring

theorem pekarCutoffSmearing_inner (Λ : ℝ) (hΛ : 0 < Λ) (x : Spatial.EuclideanSpace3)
    (η : Spatial.OnePhonon) :
    ⟪lpTranslation 2 x (physicalInverseNormCutoffSmearing (dilationAmplitude (2*Real.pi)) Λ hΛ),η⟫_ℂ=
      cutoffPacketPotential Λ hΛ (physicalFourierUnitary η) x := by
  rw [←(physicalFourierUnitary (H := ℂ)).inner_map_map,pekarCutoffSmearing_fourier,
    inner_smul_left]
  simp only [starRingEnd_apply,Complex.conj_ofReal]
  rfl

theorem pekarDensityField_cutoff_pairing (ψ : SobolevWeakSpace 1) (η : Spatial.OnePhonon)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hη : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      ((‖k‖⁻¹:ℝ):ℂ)*physicalFourierUnitary η k=
        (SpatialInteraction.Model.cutoff 1 Λ k:ℂ)*physicalFourierUnitary η k) :
    ⟪pekarDensityField ψ,η⟫_ℂ=
      ∫ x, (sobolevCoulombDensity ψ x:ℂ)*
        ⟪lpTranslation 2 x (physicalInverseNormCutoffSmearing (dilationAmplitude (2*Real.pi)) Λ hΛ),η⟫_ℂ := by
  have h := rieszRealDensity_inner_eq_cutoffPacketPotential (sobolevCoulombDensity ψ)
    (sobolevCoulombDensity_memLp_one ψ) (sobolevCoulombDensity_memLp_three ψ)
    Λ hΛ (physicalFourierUnitary η) hη
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h.trans (integral_congr_ae (Filter.Eventually.of_forall (fun x => by
    dsimp only
    rw [pekarCutoffSmearing_inner])))

end Spatial.Analysis
