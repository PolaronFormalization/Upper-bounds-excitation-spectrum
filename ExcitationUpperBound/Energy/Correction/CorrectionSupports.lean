import ExcitationUpperBound.Trial.Electron.ElectronCutoffDerivativeSupport
import ExcitationUpperBound.Energy.Correction.CorrectionDamping

/-! Compact support of every actual correction derivative and of every
explicit damping-preimage derivative. -/
noncomputable section
open MeasureTheory
namespace Spatial
open Analysis Bosons
variable {I : Type*} [Countable I]

theorem pekarCorrectionSobolevSection_component_support
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R)
    (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) (β : SobolevMultiIndex 1) :
    ∀ᵐ x ∂volume,2*R<‖x‖ →
      (pekarCorrectionSobolevSection bF R hR L hL Γ).val β x=0 :=
  electronSobolevAmplification_cutoff_component_support (electronNumberGraphBasis bF) R hR
    pekarReducedElectronInverseSobolev (pekarCorrectionFieldSection L hL Γ) β

theorem pekarCorrectionPhysicalSobolev_component_support
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R)
    (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) (β : SobolevMultiIndex 1) :
    ∀ᵐ x ∂volume,2*R<‖x‖ →
      (pekarCorrectionPhysicalSobolev bF R hR L hL Γ).val β x=0 :=
  electronSobolevAmplification_cutoff_component_support bF R hR
    pekarReducedElectronInverseSobolev (pekarCorrectionPhysicalField L hL Γ) β

theorem pekarCorrectionDampingPreimage_component_support
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R)
    (L : ℝ) (hL : 0<L) (r : ℝ) (hr0 : 0≤r) (hr1 : r<1) (z : Spatial.Bosons.BosonicFockSpace)
    (β : SobolevMultiIndex 1) :
    ∀ᵐ x ∂volume,2*R<‖x‖ →
      (pekarCorrectionDampingPreimage bF R hR L hL r hr0 hr1 z).val β x=0 :=
  electronSobolevAmplification_cutoff_component_support bF R hR
    pekarReducedElectronInverseSobolev _ β

end Spatial
