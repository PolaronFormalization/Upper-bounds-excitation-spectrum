import ExcitationUpperBound.Trial.Correction.CorrectionTranslationBounds
import ExcitationUpperBound.Pekar.PhysicalFieldCutoffBounds

/-!
# The physical cross-energy coefficient

The zero-translation internal coefficient is the original reduced-inverse
response energy. Dropping the actual electron cutoff costs √L/R.
-/

noncomputable section
set_option autoImplicit false

namespace Spatial

open MeasureTheory Bosons Analysis
open scoped InnerProductSpace

variable {I : Type*}

local notation "S" => pekarReducedInverseSquareRoot pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae
local notation "R₀" => pekarReducedInverseL2 pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae

theorem pekarCorrectionSquareRootField_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0 < L)
    (Γ : PhononNumberGraph) :
    ‖electronOperatorAmplification bF S (pekarCorrectionPhysicalField L hL Γ)‖ ≤
      Real.sqrt pekarResponseTraceBound * ‖numberGraphToFormGraph Γ‖ := by
  rw [pekarCorrectionPhysicalField_response_series, norm_smul]
  have ht : (∑' i : PekarPositiveCutoffModeIndex L,
      pekarCutoffResponseWeight L i.val * ‖pekarCutoffComplexBasis L i.val‖ ^ 2) ≤
        pekarResponseTraceBound := by
    simpa only [(pekarCutoffComplexBasis L).orthonormal.norm_eq_one, one_pow, mul_one] using
      pekarCutoffPositiveResponseWeight_trace_le L
  have h := pekarCutoffResponseFieldSeries_norm_le L (fun i => pekarCutoffComplexBasis L i.val)
    (pekarCutoffBasis_weighted_norm_summable L) (numberGraphToFormGraph Γ)
    pekarResponseTraceBound_nonneg ht
  have hhalf : ‖(-1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)

theorem pekarCorrectionUnlocalized_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0 < L)
    (Γ : PhononNumberGraph) :
    ‖electronOperatorAmplification bF R₀ (pekarCorrectionPhysicalField L hL Γ)‖ ≤
      (‖S‖ * Real.sqrt pekarResponseTraceBound) * ‖numberGraphToFormGraph Γ‖ := by
  rw [← pekarReducedInverseSquareRoot_comp_self, electronOperatorAmplification_comp,
    ContinuousLinearMap.comp_apply]
  exact (electronOperatorAmplification_apply_norm_le bF S _).trans
    ((mul_le_mul_of_nonneg_left (pekarCorrectionSquareRootField_norm bF L hL Γ)
      (norm_nonneg S)).trans_eq (by ring))

theorem pekarCorrectionPhysicalSobolev_value_cutoff
    [Countable I] (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0 < R) (L : ℝ) (hL : 0 < L) (Γ : PhononNumberGraph) :
    (pekarCorrectionPhysicalSobolev bF R hR L hL Γ).val (SobolevMultiIndex.zero 1) =
      electronOperatorAmplification bF
        (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR)
        (electronOperatorAmplification bF R₀ (pekarCorrectionPhysicalField L hL Γ)) := by
  change (electronSobolevAmplification bF
    ((sobolevCutoffOperator 1 R hR).comp pekarReducedElectronInverseSobolev)
    (pekarCorrectionPhysicalField L hL Γ)).val (SobolevMultiIndex.zero 1) = _
  rw [← electronSobolevGraphMap_amplification, electronSobolevGraphMap_cutoff_zeroth,
    electronSobolevAmplification_component]
  rfl

/-- The actual internal cross coefficient, with every physical normalization retained. -/
theorem pekarCorrection_cross_coefficient
    [Countable I] (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0 < R) (L : ℝ) (hL : 0 < L) (Γ : PhononNumberGraph) :
    ‖⟪pekarCorrectionPhysicalField L hL Γ,
        (pekarCorrectionPhysicalSobolev bF R hR L hL Γ).val (SobolevMultiIndex.zero 1)⟫_ℂ -
      (((1/4 : ℝ) * weightedFieldEnergy (pekarCutoffComplexBasis L)
        (pekarCutoffResponseWeight L) (numberGraphToFormGraph Γ) : ℝ) : ℂ)‖ ≤
      ((pekarCutoffFieldNormConstant * ‖pekarPositionWeighted‖) *
        (‖S‖ * Real.sqrt pekarResponseTraceBound)) * (Real.sqrt L / R) *
          ‖numberGraphToFormGraph Γ‖ ^ 2 := by
  rw [pekarCorrectionPhysicalSobolev_value_cutoff,
    ← pekarCorrectionPhysicalField_reduced_inverse_pairing bF L hL Γ]
  have h := pekarCorrectionPhysicalField_cutoff_pairing bF R hR L hL Γ
    (electronOperatorAmplification bF R₀ (pekarCorrectionPhysicalField L hL Γ))
  exact h.trans ((mul_le_mul_of_nonneg_left (pekarCorrectionUnlocalized_norm bF L hL Γ)
    (by positivity [pekarCutoffFieldNormConstant_nonneg])).trans_eq (by ring))

end Spatial
