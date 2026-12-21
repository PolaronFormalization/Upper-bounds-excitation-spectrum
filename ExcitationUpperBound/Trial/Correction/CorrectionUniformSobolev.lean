import ExcitationUpperBound.Trial.Correction.CorrectionTranslationBounds
import ExcitationUpperBound.Trial.Electron.ElectronSobolevGraphMaps

/-! Uniform H¹ bounds for the literal unlocalized and localized reduced-
inverse correction, directly from its proved orthogonal response series. -/
noncomputable section
namespace Spatial
open Analysis Bosons
variable {I : Type*}
local notation "S" => pekarReducedInverseSquareRoot pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae
local notation "T" => pekarReducedInverseSquareRootH1 pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae

def pekarUnlocalizedCorrectionBound : ℝ :=
  (Fintype.card (SobolevMultiIndex 1) : ℝ)*‖T‖*Real.sqrt pekarResponseTraceBound

theorem pekarUnlocalizedCorrectionBound_nonneg : 0≤pekarUnlocalizedCorrectionBound := by
  unfold pekarUnlocalizedCorrectionBound
  positivity

theorem pekarCorrectionPhysicalField_response_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) :
    ‖electronOperatorAmplification bF S (pekarCorrectionPhysicalField L hL Γ)‖≤
      Real.sqrt pekarResponseTraceBound*‖numberGraphToFormGraph Γ‖ := by
  rw [pekarCorrectionPhysicalField_response_series,norm_smul]
  have hs : ‖(-1/2:ℂ)‖=(1/2:ℝ) := by norm_num
  rw [hs]
  have ht : (∑' i : PekarPositiveCutoffModeIndex L,
      pekarCutoffResponseWeight L i.val*‖pekarCutoffComplexBasis L i.val‖^2)≤pekarResponseTraceBound := by
    simpa only [(pekarCutoffComplexBasis L).orthonormal.norm_eq_one,one_pow,mul_one] using
      pekarCutoffPositiveResponseWeight_trace_le L
  have h := pekarCutoffResponseFieldSeries_norm_le L (fun i => pekarCutoffComplexBasis L i.val)
    (pekarCutoffBasis_weighted_norm_summable L) (numberGraphToFormGraph Γ)
      pekarResponseTraceBound_nonneg ht
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤1/2)).trans_eq (by ring)

theorem pekarCorrectionUnlocalized_sobolev_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) :
    ‖electronSobolevAmplification bF pekarReducedElectronInverseSobolev
      (pekarCorrectionPhysicalField L hL Γ)‖≤
      pekarUnlocalizedCorrectionBound*‖numberGraphToFormGraph Γ‖ := by
  have hf : (T).comp S=pekarReducedElectronInverseSobolev :=
    pekarReducedInverseSquareRootH1_comp_squareRoot pekarCenteredMinimizer
      pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
      pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae
  rw [← hf,← electronSobolevAmplification_comp,ContinuousLinearMap.comp_apply]
  have h := ((electronSobolevAmplification bF T).le_opNorm
    (electronOperatorAmplification bF S (pekarCorrectionPhysicalField L hL Γ))).trans
      (mul_le_mul (electronSobolevAmplification_norm_le bF T)
        (pekarCorrectionPhysicalField_response_norm bF L hL Γ) (norm_nonneg _) (by positivity))
  exact h.trans_eq (by unfold pekarUnlocalizedCorrectionBound; ring)

def pekarLocalizedCorrectionBound : ℝ :=
  sobolevCutoffUniformConstant 1*pekarUnlocalizedCorrectionBound

theorem pekarLocalizedCorrectionBound_nonneg : 0≤pekarLocalizedCorrectionBound :=
  mul_nonneg (sobolevCutoffUniformConstant_nonneg 1) pekarUnlocalizedCorrectionBound_nonneg

theorem pekarCorrectionPhysicalSobolev_uniform_norm [Countable I]
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R) (hR1 : 1≤R)
    (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) :
    ‖pekarCorrectionPhysicalSobolev bF R hR L hL Γ‖≤
      pekarLocalizedCorrectionBound*‖numberGraphToFormGraph Γ‖ := by
  change ‖electronSobolevAmplification bF
    ((sobolevCutoffOperator 1 R hR).comp pekarReducedElectronInverseSobolev)
      (pekarCorrectionPhysicalField L hL Γ)‖≤_
  rw [← electronSobolevGraphMap_amplification]
  apply (electronSobolevGraphMap_norm_le bF _ _).trans
  exact (mul_le_mul (sobolevCutoffOperator_uniform_norm 1 R hR hR1)
    (pekarCorrectionUnlocalized_sobolev_norm bF L hL Γ) (norm_nonneg _)
      (sobolevCutoffUniformConstant_nonneg 1)).trans_eq (by
        unfold pekarLocalizedCorrectionBound
        ring)

end Spatial
