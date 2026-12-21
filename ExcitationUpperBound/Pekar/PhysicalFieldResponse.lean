import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffResponsePairings
import ExcitationUpperBound.Energy.Correction.CorrectionIdentification

/-! Exact cutoff-response energy of the physical correction field used by
the actual projected trial. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial
open Analysis Bosons
variable {I : Type*}
local notation "S" => pekarReducedInverseSquareRoot pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae
local notation "R" => pekarReducedInverseL2 pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae

theorem pekarCorrectionPhysicalField_response_norm_sq
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0 < L)
    (u : PhononNumberGraph) :
    ‖electronOperatorAmplification b S (pekarCorrectionPhysicalField L hL u)‖^2 =
      (1/4 : ℝ) * weightedFieldEnergy (pekarCutoffComplexBasis L)
        (pekarCutoffResponseWeight L) (numberGraphToFormGraph u) :=
  pekarCutoffQuadraticResponse_numberGraph b L hL u

theorem pekarCorrectionPhysicalField_reduced_inverse_pairing
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0 < L)
    (u : PhononNumberGraph) :
    ⟪pekarCorrectionPhysicalField L hL u,
      electronOperatorAmplification b R (pekarCorrectionPhysicalField L hL u)⟫_ℂ =
      (((1/4 : ℝ) * weightedFieldEnergy (pekarCutoffComplexBasis L)
        (pekarCutoffResponseWeight L) (numberGraphToFormGraph u) : ℝ) : ℂ) := by
  rw [pekarReducedInverseAmplification_pairing,
    pekarCorrectionPhysicalField_response_norm_sq]

end Spatial
