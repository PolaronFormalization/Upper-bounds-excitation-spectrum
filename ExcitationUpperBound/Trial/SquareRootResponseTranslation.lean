import ExcitationUpperBound.Energy.Cross.CrossFieldKernel
import ExcitationUpperBound.Trial.Squeezing.FiniteSqueezedTranslation

/-! Arbitrarily small losses in the translation modulus of the actual
square-root response factor. Constants are uniform in both spectral
selection and the number of additional squeezed vacuum modes. -/
noncomputable section
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory
namespace Spatial
open Bosons Analysis
variable {I J : Type*}

theorem electronUnitaryMap_norm_le
    (U : Spatial.Bosons.BosonicFockSpace ≃ₗᵢ[ℂ] Spatial.Bosons.BosonicFockSpace) (F : Spatial.Bosons.ElectronPhononSpace) :
    ‖U.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume F‖≤‖F‖ := by
  have h : ‖U.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume F‖≤1*‖F‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [U.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL F] with x hx
    rw [hx,one_mul]
    exact (U.norm_map (F x)).le
  simpa only [one_mul] using h

theorem pekarSquareRootResponse_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0<L)
    (Γ : PhononNumberGraph) :
    ‖pekarSquareRootResponse bF L hL Γ‖≤
      Real.sqrt pekarResponseTraceBound*‖numberGraphToFormGraph Γ‖ :=
  pekarCorrectionSquareRootField_norm bF L hL Γ

theorem pekarSquareRootResponse_translation_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (L : ℝ) (hL : 0<L), 1≤L →
      ∀ (Γ : PhononNumberGraph) (y : Spatial.EuclideanSpace3),
      ‖(fockTranslation b y).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        (pekarSquareRootResponse bF L hL Γ)-pekarSquareRootResponse bF L hL Γ‖≤
      C*(Real.sqrt L*‖y‖*‖numberGraphToFormGraph Γ‖+
        ‖secondQuantizationNumberGraph b (oneBosonTranslation y) (numberGraphToFormGraph Γ)-
          numberGraphToFormGraph Γ‖) := by
  obtain ⟨C,hC,h⟩ := pekarCutoffResponseFieldSeries_translation_bound (J := J)
  refine ⟨C,hC,fun bF b L hL hL1 Γ y => ?_⟩
  unfold pekarSquareRootResponse
  rw [pekarCorrectionPhysicalField_response_series,map_smul,← smul_sub,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : ‖(-1/2:ℂ)‖≤1)).trans
    (h L hL1 b y (numberGraphToFormGraph Γ))

/-- Global Hölder translation estimate for the fixed regular response.
The exponent approaches one as the chosen integer moment increases. -/
theorem pekarSelectedSquareRootResponse_translation_bound (n r : ℕ) (hr : 0<r) :
    ∃ C : ℝ, 0≤C ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (L : ℝ) (hL : 0<L), 1≤L →
      ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η)
      (v : Fin (n+1) → ℂ) (y : Spatial.EuclideanSpace3),
      ‖(fockTranslation b y).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        (pekarSquareRootResponse bF L hL (a.numberTrialMap v))-
          pekarSquareRootResponse bF L hL (a.numberTrialMap v)‖≤
      C*(Real.sqrt L*‖y‖)^(1-(1/2:ℝ)/(r:ℝ))*‖a.physicalVector v‖ := by
  obtain ⟨A,hA,ha⟩ := pekarSquareRootResponse_translation_bound (I := I) (J := J)
  obtain ⟨B,hB,hb⟩ := pekarFiniteSqueezedTrial_translation_numberHalf_bound n r hr
  let N := finiteSqueezedTrialNumberHalfConstant pekarTrialSqueezingGap pekarResponseTraceBound
    (pekarTrialParticleBound n)
  have hN : 0≤N := Real.sqrt_nonneg _
  let C := A*(N+B)+2*Real.sqrt pekarResponseTraceBound*N
  have hC : 0≤C := by dsimp only [C]; positivity
  refine ⟨C,hC,fun bF b L hL hL1 ε η a v y => ?_⟩
  let x := Real.sqrt L*‖y‖
  let q : ℝ := 1-(1/2:ℝ)/(r:ℝ)
  have hr1 : (1:ℝ)≤(r:ℝ) := by exact_mod_cast hr
  have hq0 : 0≤q := by dsimp only [q]; have h := div_le_one (by positivity : (0:ℝ)<r) |>.mpr (by linarith : (1/2:ℝ)≤r); linarith
  have hq1 : q≤1 := by
    dsimp only [q]
    linarith [div_nonneg (by norm_num : (0:ℝ)≤1/2) (by positivity : (0:ℝ)≤r)]
  have hx : 0≤x := mul_nonneg (Real.sqrt_nonneg L) (norm_nonneg y)
  have hform : numberGraphToFormGraph (a.numberTrialMap v)=a.trialMap v := by
    exact finiteSqueezedNumberTrialMap_form a.basis a.weight a.weight_lt_one a.occupation v
  have hhalf : ‖numberGraphToFormGraph (a.numberTrialMap v)‖≤N*‖a.physicalVector v‖ := by
    rw [hform]
    exact a.trialMap_numberHalf_norm_le v
  have hsmall := ha bF b L hL hL1 (a.numberTrialMap v) y
  rw [hform] at hsmall
  have htrans := hb L hL1 ε η a b v y
  have hlarge : ‖(fockTranslation b y).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
      (pekarSquareRootResponse bF L hL (a.numberTrialMap v))-
        pekarSquareRootResponse bF L hL (a.numberTrialMap v)‖≤
      (2*Real.sqrt pekarResponseTraceBound*N)*‖a.physicalVector v‖ := by
    apply (norm_sub_le _ _).trans
    have hnorm := (pekarSquareRootResponse_norm bF L hL (a.numberTrialMap v)).trans
      (mul_le_mul_of_nonneg_left hhalf (Real.sqrt_nonneg _))
    have ht := (electronUnitaryMap_norm_le (fockTranslation b y) _).trans hnorm
    exact (add_le_add ht hnorm).trans_eq (by ring)
  change _≤C*x^q*‖a.physicalVector v‖
  by_cases hx1 : x≤1
  · have hxx : x≤x^q := Real.self_le_rpow_of_le_one hx hx1 hq1
    have hfirst : x*‖a.trialMap v‖≤N*x^q*‖a.physicalVector v‖ := by
      calc
        _ ≤ x*(N*‖a.physicalVector v‖) := mul_le_mul_of_nonneg_left
          (a.trialMap_numberHalf_norm_le v) hx
        _ ≤ x^q*(N*‖a.physicalVector v‖) := mul_le_mul_of_nonneg_right hxx (by positivity)
        _ = _ := by ring
    have hh := hsmall.trans (mul_le_mul_of_nonneg_left (add_le_add hfirst htrans) hA)
    apply hh.trans
    have hcoef : A*(N+B)≤C := by
      dsimp only [C]
      exact le_add_of_nonneg_right (by positivity)
    exact (show A*(N*x^q*‖a.physicalVector v‖+B*x^q*‖a.physicalVector v‖)=
      (A*(N+B))*x^q*‖a.physicalVector v‖ by ring).le.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef
          (Real.rpow_nonneg hx _)) (norm_nonneg _))
  · have hxp : 1≤x^q := Real.one_le_rpow (le_of_not_ge hx1) hq0
    have hcoef : 2*Real.sqrt pekarResponseTraceBound*N≤C := by
      dsimp only [C]
      exact le_add_of_nonneg_left (by positivity)
    exact hlarge.trans ((mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans
      (show C*‖a.physicalVector v‖≤C*x^q*‖a.physicalVector v‖ from
        mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)))

end Spatial
