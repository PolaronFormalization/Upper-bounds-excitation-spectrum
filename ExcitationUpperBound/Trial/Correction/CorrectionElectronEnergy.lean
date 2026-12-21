import ExcitationUpperBound.Pekar.Electron.ReducedElectronVectorForm
import ExcitationUpperBound.Pekar.PhysicalFieldResponse

/-! The actual unlocalized correction has exactly the cutoff response
energy. This identifies the leading correction kinetic term in the
original electron form, with the physical normalization unchanged. -/
noncomputable section
namespace Spatial
open Analysis Bosons
variable {I : Type*} [Countable I]

theorem pekarCorrectionUnlocalized_electron_energy
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) :
    pekarPhysicalElectronForm bF pekarCenteredMinimizer
      (electronSobolevAmplification bF pekarReducedElectronInverseSobolev
        (pekarCorrectionPhysicalField L hL Γ)) =
      (1/4 : ℝ) * weightedFieldEnergy (pekarCutoffComplexBasis L)
        (pekarCutoffResponseWeight L) (numberGraphToFormGraph Γ) := by
  rw [pekarReducedElectronInverseSobolev,pekarReducedElectronVector_energy,
    pekarCorrectionPhysicalField_response_norm_sq]

end Spatial
