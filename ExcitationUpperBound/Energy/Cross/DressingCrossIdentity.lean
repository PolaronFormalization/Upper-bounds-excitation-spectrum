import ExcitationUpperBound.Energy.Cross.DressingCrossKernel
import ExcitationUpperBound.Trial.Translation.RelativeElectronPairingIntegrability
import ExcitationUpperBound.Energy.Correction.CorrectionSupports

/-! Absolute integrability and the exact original projection identity for
the constant-dressing mixed kernel. -/

noncomputable section
namespace Spatial
open MeasureTheory Analysis Bosons
open scoped InnerProductSpace
variable {I J : Type*} [Countable I]
local notation "ψ" => pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)

theorem pekarElectronTensor_integrable (u : Spatial.Bosons.BosonicFockSpace) :
    Integrable (tensorEmbedding volume ψ u) := by
  have hψ : Integrable ψ := pekarCenteredRepresentative_integrable.congr pekarCenteredRepresentative_ae.symm
  exact (hψ.smul_const u).congr (tensorEmbedding_ae volume ψ u).symm

theorem pekarCorrectionPhysicalSobolev_component_integrable
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R)
    (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) (β : SobolevMultiIndex 1) :
    Integrable ((pekarCorrectionPhysicalSobolev bF R hR L hL Γ).val β) :=
  compactElectron_integrable _ (2*R)
    (pekarCorrectionPhysicalSobolev_component_support bF R hR L hL Γ β)

theorem pekarDressingCrossKernel_integrable
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0<R)
    (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) :
    Integrable (pekarDressingCrossKernel b bF α P R hR L hL Γ) :=
  relativeElectronPairing_integrable b P (pekarCoherentDisplacement α P) _ _
    (pekarElectronTensor_integrable _)
    (pekarCorrectionPhysicalSobolev_component_integrable bF R hR L hL Γ _)

theorem pekarDressingCrossKernel_integral_eq
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0<R)
    (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) :
    (∫ y,pekarDressingCrossKernel b bF α P R hR L hL Γ y)=
      ⟪fiberTrialProjection b P (pekarCoherentDisplacement α P)
          (tensorEmbedding volume ψ
            (ordinaryFieldHalfMap (momentumDressedPekarField α P) (numberGraphToFormGraph Γ))),
        (pekarCorrectionFiberFormInput b bF α P R hR L hL Γ).val⟫_ℂ := by
  rw [pekarCorrectionFiberFormInput_physical_value]
  exact (relativeElectronPairing_integral b P (pekarCoherentDisplacement α P) _ _
    (pekarElectronTensor_integrable _)
    (pekarCorrectionPhysicalSobolev_component_integrable bF R hR L hL Γ _)).symm

end Spatial
