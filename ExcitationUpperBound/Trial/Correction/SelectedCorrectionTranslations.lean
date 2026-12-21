import ExcitationUpperBound.Trial.SquareRootResponseTranslation
import ExcitationUpperBound.Trial.Correction.CorrectionUniformSobolev
import ExcitationUpperBound.Energy.Correction.CorrectionNumberRegularity

/-! Uniform physical norms and phonon translation moduli of every actual
correction component on the concrete selected squeezed trial spaces. -/
noncomputable section
set_option maxHeartbeats 700000
open MeasureTheory
namespace Spatial
open Analysis Bosons
variable {I J : Type*} [Countable I]
local notation "T" => pekarReducedInverseSquareRootH1 pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae

def pekarSelectedCorrectionNormBound (n : ℕ) : ℝ :=
  pekarLocalizedCorrectionBound*finiteSqueezedTrialNumberHalfConstant
    pekarTrialSqueezingGap pekarResponseTraceBound (pekarTrialParticleBound n)

theorem pekarSelectedCorrectionNormBound_nonneg (n : ℕ) : 0≤pekarSelectedCorrectionNormBound n :=
  mul_nonneg pekarLocalizedCorrectionBound_nonneg (Real.sqrt_nonneg _)

theorem pekarSelectedCorrection_component_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (n : ℕ) (L : ℝ) (hL : 0<L)
    (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η) (v : Fin (n+1) → ℂ)
    (R : ℝ) (hR : 0<R) (hR1 : 1≤R) (β : SobolevMultiIndex 1) :
    ‖(pekarCorrectionPhysicalSobolev bF R hR L hL (a.numberTrialMap v)).val β‖≤
      pekarSelectedCorrectionNormBound n*‖a.physicalVector v‖ := by
  have h := (PiLp.norm_apply_le
    (pekarCorrectionPhysicalSobolev bF R hR L hL (a.numberTrialMap v)).val β).trans
    (pekarCorrectionPhysicalSobolev_uniform_norm bF R hR hR1 L hL (a.numberTrialMap v))
  have hform : numberGraphToFormGraph (a.numberTrialMap v)=a.trialMap v :=
    finiteSqueezedNumberTrialMap_form a.basis a.weight a.weight_lt_one a.occupation v
  rw [hform] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (a.trialMap_numberHalf_norm_le v)
    pekarLocalizedCorrectionBound_nonneg).trans_eq (by unfold pekarSelectedCorrectionNormBound; ring))

theorem pekarCorrectionPhysicalSobolev_squareRootResponse
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R)
    (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) :
    pekarCorrectionPhysicalSobolev bF R hR L hL Γ=
      electronSobolevAmplification bF ((sobolevCutoffOperator 1 R hR).comp T)
        (pekarSquareRootResponse bF L hL Γ) := by
  rw [pekarCorrectionPhysicalSobolev_response_series,pekarSquareRootResponse,
    pekarCorrectionPhysicalField_response_series,map_smul]

theorem pekarSelectedCorrection_translation_bound (n r : ℕ) (hr : 0<r) :
    ∃ C : ℝ,0≤C ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (L : ℝ) (hL : 0<L),1≤L →
      ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η) (v : Fin (n+1) → ℂ)
      (R : ℝ) (hR : 0<R),1≤R → ∀ (β : SobolevMultiIndex 1) (y : Spatial.EuclideanSpace3),
      ‖(fockTranslation b y).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        ((pekarCorrectionPhysicalSobolev bF R hR L hL (a.numberTrialMap v)).val β)-
          (pekarCorrectionPhysicalSobolev bF R hR L hL (a.numberTrialMap v)).val β‖≤
        C*(Real.sqrt L*‖y‖)^(1-(1/2:ℝ)/(r:ℝ))*‖a.physicalVector v‖ := by
  obtain ⟨C,hC,h⟩ := pekarSelectedSquareRootResponse_translation_bound (I := I) (J := J) n r hr
  let B := sobolevCutoffUniformConstant 1*‖T‖
  have hB : 0≤B := mul_nonneg (sobolevCutoffUniformConstant_nonneg 1) (norm_nonneg T)
  refine ⟨B*C,mul_nonneg hB hC,?_⟩
  intro bF b L hL hL1 ε η a v R hR hR1 β y
  let A := (sobolevCoordinateCLM 1 β).comp ((sobolevCutoffOperator 1 R hR).comp T)
  let U := (fockTranslation b y).toContinuousLinearEquiv.toContinuousLinearMap
  let F := pekarSquareRootResponse bF L hL (a.numberTrialMap v)
  have hA : ‖A‖≤B := by
    have hc := ((sobolevCutoffOperator 1 R hR).opNorm_comp_le T).trans
      (mul_le_mul_of_nonneg_right (sobolevCutoffOperator_uniform_norm 1 R hR hR1) (norm_nonneg T))
    exact ((sobolevCoordinateCLM 1 β).opNorm_comp_le _).trans
      ((mul_le_mul (sobolevCoordinateCLM_norm_le 1 β) hc
        (norm_nonneg ((sobolevCutoffOperator 1 R hR).comp T)) zero_le_one).trans_eq (one_mul _))
  rw [pekarCorrectionPhysicalSobolev_squareRootResponse,electronSobolevAmplification_component]
  change ‖U.compLpL 2 volume (electronOperatorAmplification bF A F)-
    electronOperatorAmplification bF A F‖≤_
  have hn := DFunLike.congr_fun (electronOperatorAmplification_naturality bF bF A U) F
  change electronOperatorAmplification bF A (U.compLpL 2 volume F)=
    U.compLpL 2 volume (electronOperatorAmplification bF A F) at hn
  rw [← hn,← map_sub]
  have he : ‖electronOperatorAmplification bF A‖≤B :=
    (electronOperatorAmplification_norm_le bF A).trans hA
  exact ((electronOperatorAmplification bF A).le_opNorm _).trans
    ((mul_le_mul he (h bF b L hL hL1 ε η a v y) (norm_nonneg _) hB).trans_eq (by ring))

end Spatial
