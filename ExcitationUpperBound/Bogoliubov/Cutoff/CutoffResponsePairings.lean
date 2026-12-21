import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffQuadraticResponse
import ExcitationUpperBound.Trial.Electron.ElectronOperatorAmplificationLaws
import ExcitationUpperBound.Fock.NumberWeightedElectronField

/-! The response identity on the unchanged physical field section, including
its original reduced-inverse pairing and the higher-number graph section. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
set_option maxHeartbeats 1000000
variable {I : Type*}
local notation "cv" => dilationAmplitude (2 * Real.pi)
local notation "ψ₀" => pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)
local notation "S" => pekarReducedInverseSquareRoot pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae
local notation "R" => pekarReducedInverseL2 pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae

theorem pekarReducedInverseAmplification_pairing
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (F : Spatial.Bosons.ElectronPhononSpace) :
    ⟪F, electronOperatorAmplification b R F⟫_ℂ =
      ((‖electronOperatorAmplification b S F‖^2 : ℝ) : ℂ) := by
  have hself : (S).adjoint = S :=
    (pekarReducedInverseSquareRoot_isPositive pekarCenteredMinimizer pekarCenteredMinimizer_mass
      pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
      pekarHessianRealProfile_pos pekarHessianRealProfile_ae).isSymmetric.clm_adjoint_eq
  have hsq := pekarReducedInverseSquareRoot_comp_self pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae
  have h := electronOperatorAmplification_inner_adjoint b S F (electronOperatorAmplification b S F)
  rw [hself, ← ContinuousLinearMap.comp_apply, ← electronOperatorAmplification_comp, hsq] at h
  rw [← h, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

/-- Exact original reduced-inverse pairing; its value is real and equals the
cutoff response series on every vector of the original number-form domain. -/
theorem pekarCutoffQuadraticResponse_pairing
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0 < L)
    (u : PhononNumberFormGraph) :
    let F := electronAnnihilationProduct pekarComplexInternalProjection 0
        (physicalInverseNormCutoffSmearing (-cv) L hL) ψ₀ u +
      electronCreationProduct pekarComplexInternalProjection 0
        (physicalInverseNormCutoffSmearing (-cv) L hL) ψ₀ u
    ⟪F, electronOperatorAmplification b R F⟫_ℂ =
      (((1/4 : ℝ) * weightedFieldEnergy (pekarCutoffComplexBasis L) (pekarCutoffResponseWeight L) u : ℝ) : ℂ) := by
  dsimp only
  rw [pekarReducedInverseAmplification_pairing, pekarCutoffQuadraticResponse_norm_sq]

/-- The actual complete number-valued field section embeds to precisely
the same ambient sum of ordinary annihilation and creation. -/
theorem numberWeightedElectronField_ambient_eq_products
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3) (g f : Spatial.Bosons.OneBoson)
    (u : PhononNumberGraph) :
    (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
      (numberWeightedElectronField A y g f u) =
      electronAnnihilationProduct A y g f (numberGraphToFormGraph u) +
        electronCreationProduct A y g f (numberGraphToFormGraph u) := by
  apply Lp.ext
  exact (numberWeightedElectronField_ambient_ae A y g f u).trans
    (electronFieldProduct_ae A y g f (numberGraphToFormGraph u)).symm

/-- The higher-number section used by the concrete corrected physical trial
has exactly the same diagonal cutoff-response energy. -/
theorem pekarCutoffQuadraticResponse_numberGraph
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0 < L)
    (u : PhononNumberGraph) :
    ‖electronOperatorAmplification b S
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
        (numberWeightedElectronField pekarComplexInternalProjection 0
          (physicalInverseNormCutoffSmearing (-cv) L hL) ψ₀ u))‖^2 =
      (1/4 : ℝ) * weightedFieldEnergy (pekarCutoffComplexBasis L) (pekarCutoffResponseWeight L)
        (numberGraphToFormGraph u) := by
  rw [numberWeightedElectronField_ambient_eq_products]
  exact pekarCutoffQuadraticResponse_norm_sq b L hL (numberGraphToFormGraph u)

end Spatial.Analysis
