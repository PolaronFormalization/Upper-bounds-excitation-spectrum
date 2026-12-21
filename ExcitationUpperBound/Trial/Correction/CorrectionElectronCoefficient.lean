import ExcitationUpperBound.Trial.Correction.CorrectionUniformSobolev
import ExcitationUpperBound.Trial.Correction.CorrectionElectronEnergy
import ExcitationUpperBound.Pekar.PhysicalFieldCutoffBounds
import ExcitationUpperBound.Trial.Electron.ElectronSobolevGraphTranslations

/-! The actual electron part of the translated correction energy. Its
leading coefficient is the cutoff quadratic response, with quantitative
spatial-cutoff and translation errors on the original H¹ graph. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
variable {I H : Type*} [Countable I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "EH" => Lp H 2 (volume : Measure Spatial.EuclideanSpace3)

theorem pekarElectronVectorSesq_self (b : HilbertBasis I ℂ H)
    (u : SobolevWeakSpace 1) (hm : ‖u.val (SobolevMultiIndex.zero 1)‖^2=1)
    (he : pekarElectronEnergy u=pekarMassEnergy 1) (G : ResidualElectronSobolevSpace H) :
    pekarElectronVectorSesq b u hm he G G=(pekarPhysicalElectronForm b u G : ℂ) := by
  apply Complex.ext
  · exact pekarElectronVectorSesq_re_self b u hm he G
  · have h := congrArg Complex.im (pekarElectronVectorSesq_conj_symm b u hm he G G)
    change -(pekarElectronVectorSesq b u hm he G G).im=(pekarElectronVectorSesq b u hm he G G).im at h
    change (pekarElectronVectorSesq b u hm he G G).im=0
    linarith

theorem electronAmplifiedCutoff_norm (b : HilbertBasis I ℂ H)
    (R : ℝ) (hR : 0<R) (F : EH) :
    ‖electronOperatorAmplification b (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR) F‖≤‖F‖ := by
  have hC : ‖spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [spatialCutoffDerivativeMultiplier_zero,one_mul]
    exact norm_cutoffLp_le 2 R f
  exact ((electronOperatorAmplification b _).le_opNorm F).trans
    (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right
      ((electronOperatorAmplification_norm_le b _).trans hC) (norm_nonneg F)))

theorem electronAmplifiedCutoff_double_tail (b : HilbertBasis I ℂ H)
    (R : ℝ) (hR : 0<R) (F : EH) :
    let C := electronOperatorAmplification b (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR)
    ‖C (C F)-F‖≤2*‖C F-F‖ := by
  dsimp only
  let C := electronOperatorAmplification b (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR)
  have he : C (C F)-F=C (C F-F)+(C F-F) := by rw [map_sub]; abel
  change ‖C (C F)-F‖≤2*‖C F-F‖
  rw [he]
  exact (norm_add_le _ _).trans
    ((add_le_add (electronAmplifiedCutoff_norm b R hR (C F-F)) le_rfl).trans_eq (by ring))

end Spatial.Analysis

namespace Spatial
open Analysis Bosons
variable {I : Type*} [Countable I]
local notation "ψ" => pekarCenteredMinimizer
local notation "hm" => pekarCenteredMinimizer_mass
local notation "he" => pekarCenteredMinimizer_energy

theorem pekarCorrectionUnlocalized_electron_pairing
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) :
    let F := pekarCorrectionPhysicalField L hL Γ
    let X := electronSobolevAmplification bF pekarReducedElectronInverseSobolev F
    ⟪electronOperatorAmplification bF (pekarElectronExcitationProjection ψ) F,
      X.val (SobolevMultiIndex.zero 1)⟫_ℂ =
      (((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis L)
        (pekarCutoffResponseWeight L) (numberGraphToFormGraph Γ) : ℝ) : ℂ) := by
  dsimp only
  rw [← pekarReducedElectronVector_weak_form_left ψ hm he pekarHessianRealProfile
    pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae]
  rw [← pekarReducedElectronInverseSobolev,pekarElectronVectorSesq_self]
  congr 1
  exact pekarCorrectionUnlocalized_electron_energy bF L hL Γ

theorem pekarCorrection_electron_coefficient_bound_raw
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R)
    (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) (y : Spatial.EuclideanSpace3) :
    let F := pekarCorrectionPhysicalField L hL Γ
    let X := electronSobolevAmplification bF pekarReducedElectronInverseSobolev F
    let U := pekarCorrectionPhysicalSobolev bF R hR L hL Γ
    let QF := electronOperatorAmplification bF (pekarElectronExcitationProjection ψ) F
    let C := electronOperatorAmplification bF (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR)
    ‖pekarElectronVectorSesq bF ψ hm he U (electronSobolevTranslation bF y U) -
      (((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis L)
        (pekarCutoffResponseWeight L) (numberGraphToFormGraph Γ) : ℝ) : ℂ)‖≤
      sobolevCutoffCommutatorConstant*R⁻¹*‖X‖*‖U‖+
        3*‖QF‖*‖U‖*‖y‖+2*‖C QF-QF‖*‖X‖ := by
  dsimp only
  let F := pekarCorrectionPhysicalField L hL Γ
  let X := electronSobolevAmplification bF pekarReducedElectronInverseSobolev F
  let U := pekarCorrectionPhysicalSobolev bF R hR L hL Γ
  let QF := electronOperatorAmplification bF (pekarElectronExcitationProjection ψ) F
  let C := electronOperatorAmplification bF (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR)
  let c : ℂ := (((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis L)
    (pekarCutoffResponseWeight L) (numberGraphToFormGraph Γ) : ℝ) : ℂ)
  have hU : U=electronSobolevGraphMap bF (sobolevCutoffOperator 1 R hR) X := by
    rw [electronSobolevGraphMap_amplification]
    rfl
  have hU₀ : U.val (SobolevMultiIndex.zero 1)=C (X.val (SobolevMultiIndex.zero 1)) := by
    rw [hU,electronSobolevGraphMap_cutoff_zeroth]
  have hself : ⟪QF,X.val (SobolevMultiIndex.zero 1)⟫_ℂ=c :=
    pekarCorrectionUnlocalized_electron_pairing bF L hL Γ
  have hweak := pekarReducedElectronVector_cutoff_weak_defect ψ hm he pekarHessianRealProfile
    pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae
    bF R hR F (electronSobolevTranslation bF y U)
  change ‖pekarElectronVectorSesq bF ψ hm he U (electronSobolevTranslation bF y U)-
    ⟪C QF,(electronSobolevTranslation bF y U).val (SobolevMultiIndex.zero 1)⟫_ℂ‖≤
      sobolevCutoffCommutatorConstant*R⁻¹*‖X‖*‖electronSobolevTranslation bF y U‖ at hweak
  rw [electronSobolevTranslation_component,electronSobolevTranslation_norm] at hweak
  have hsplit :
      ⟪C QF,electronTranslationL2 y (U.val (SobolevMultiIndex.zero 1))⟫_ℂ-c=
        ⟪C QF,electronTranslationL2 y (U.val (SobolevMultiIndex.zero 1))-U.val (SobolevMultiIndex.zero 1)⟫_ℂ+
          ⟪C (C QF)-QF,X.val (SobolevMultiIndex.zero 1)⟫_ℂ := by
    rw [inner_sub_right,inner_sub_left,hself,hU₀]
    have hs : ⟪C (C QF),X.val (SobolevMultiIndex.zero 1)⟫_ℂ=
        ⟪C QF,C (X.val (SobolevMultiIndex.zero 1))⟫_ℂ :=
      electronAmplifiedCutoff_symmetric bF R hR _ _
    rw [hs]
    ring
  have hfirst :
      ‖⟪C QF,electronTranslationL2 y (U.val (SobolevMultiIndex.zero 1))-U.val (SobolevMultiIndex.zero 1)⟫_ℂ‖≤
        3*‖QF‖*‖U‖*‖y‖ := by
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul (electronAmplifiedCutoff_norm bF R hR QF)
        (residualElectronSobolev_translation_norm_sub_le bF U y) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
  have hsecond : ‖⟪C (C QF)-QF,X.val (SobolevMultiIndex.zero 1)⟫_ℂ‖≤2*‖C QF-QF‖*‖X‖ := by
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (electronAmplifiedCutoff_double_tail bF R hR QF)
        (PiLp.norm_apply_le X.val _) (norm_nonneg _) (by positivity))
  have hcoeff : ‖⟪C QF,electronTranslationL2 y (U.val (SobolevMultiIndex.zero 1))⟫_ℂ-c‖≤
      3*‖QF‖*‖U‖*‖y‖+2*‖C QF-QF‖*‖X‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hfirst hsecond)
  exact (norm_sub_le_norm_sub_add_norm_sub _
    ⟪C QF,electronTranslationL2 y (U.val (SobolevMultiIndex.zero 1))⟫_ℂ _).trans
      ((add_le_add hweak hcoeff).trans_eq (by ring))

def pekarCorrectionElectronCoefficientConstant : ℝ :=
  sobolevCutoffCommutatorConstant*pekarUnlocalizedCorrectionBound*pekarLocalizedCorrectionBound+
    6*pekarCutoffFieldNormConstant*pekarLocalizedCorrectionBound+
    4*pekarCutoffFieldNormConstant*‖pekarPositionWeighted‖*pekarUnlocalizedCorrectionBound

theorem pekarCorrectionElectronCoefficientConstant_nonneg :
    0≤pekarCorrectionElectronCoefficientConstant := by
  unfold pekarCorrectionElectronCoefficientConstant
  positivity [sobolevCutoffCommutatorConstant_nonneg,pekarUnlocalizedCorrectionBound_nonneg,
    pekarLocalizedCorrectionBound_nonneg,pekarCutoffFieldNormConstant_nonneg]

/-- The exact localized translated electron coefficient differs from its
actual cutoff response by C√L(R⁻¹+|y|), uniformly in both cutoffs. -/
theorem pekarCorrection_electron_coefficient_bound
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (R : ℝ) (hR : 0<R) (hR1 : 1≤R)
    (L : ℝ) (hL : 0<L) (hL1 : 1≤L) (Γ : PhononNumberGraph) (y : Spatial.EuclideanSpace3) :
    let U := pekarCorrectionPhysicalSobolev bF R hR L hL Γ
    ‖pekarElectronVectorSesq bF ψ hm he U (electronSobolevTranslation bF y U) -
      (((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis L)
        (pekarCutoffResponseWeight L) (numberGraphToFormGraph Γ) : ℝ) : ℂ)‖≤
      pekarCorrectionElectronCoefficientConstant*Real.sqrt L*(R⁻¹+‖y‖)*
        ‖numberGraphToFormGraph Γ‖^2 := by
  dsimp only
  let F := pekarCorrectionPhysicalField L hL Γ
  let X := electronSobolevAmplification bF pekarReducedElectronInverseSobolev F
  let U := pekarCorrectionPhysicalSobolev bF R hR L hL Γ
  let QF := electronOperatorAmplification bF (pekarElectronExcitationProjection ψ) F
  let C := electronOperatorAmplification bF (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR)
  let n := ‖numberGraphToFormGraph Γ‖
  let A := pekarUnlocalizedCorrectionBound
  let B := pekarLocalizedCorrectionBound
  let V := pekarCutoffFieldNormConstant
  let M := ‖pekarPositionWeighted‖
  let K₁ := sobolevCutoffCommutatorConstant*A*B
  let K₂ := 6*V*B
  let K₃ := 4*V*M*A
  have hA : 0≤A := pekarUnlocalizedCorrectionBound_nonneg
  have hB : 0≤B := pekarLocalizedCorrectionBound_nonneg
  have hV : 0≤V := pekarCutoffFieldNormConstant_nonneg
  have hM : 0≤M := norm_nonneg _
  have hn : 0≤n := norm_nonneg _
  have hK₁ : 0≤K₁ := mul_nonneg (mul_nonneg sobolevCutoffCommutatorConstant_nonneg hA) hB
  have hK₂ : 0≤K₂ := mul_nonneg (mul_nonneg (by norm_num) hV) hB
  have hK₃ : 0≤K₃ := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hV) hM) hA
  have hX : ‖X‖≤A*n := pekarCorrectionUnlocalized_sobolev_norm bF L hL Γ
  have hU : ‖U‖≤B*n := pekarCorrectionPhysicalSobolev_uniform_norm bF R hR hR1 L hL Γ
  have hQ : ‖QF‖≤2*V*Real.sqrt L*n := by
    have hnorm := (electronOperatorAmplification_norm_le bF (pekarElectronExcitationProjection ψ)).trans
      (pekarElectronExcitationProjection_norm_le ψ hm)
    exact ((electronOperatorAmplification bF _).le_opNorm F).trans
      ((mul_le_mul hnorm (pekarCorrectionPhysicalField_norm L hL Γ) (norm_nonneg _) (by norm_num)).trans_eq (by ring))
  have htail : ‖C QF-QF‖≤2*V*M*(Real.sqrt L/R)*n :=
    pekarCorrectionPhysicalField_excitation_cutoff_tail bF R hR L hL Γ
  have hsqrt : 1≤Real.sqrt L := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL1
  have h₁ : sobolevCutoffCommutatorConstant*R⁻¹*‖X‖*‖U‖≤K₁*Real.sqrt L*R⁻¹*n^2 := by
    have hx := mul_le_mul_of_nonneg_left hX
      (mul_nonneg sobolevCutoffCommutatorConstant_nonneg (inv_nonneg.mpr hR.le))
    have hu := mul_le_mul hx hU (norm_nonneg _)
      (mul_nonneg (mul_nonneg sobolevCutoffCommutatorConstant_nonneg (inv_nonneg.mpr hR.le))
        (mul_nonneg hA hn))
    have hs : K₁*R⁻¹*n^2≤K₁*Real.sqrt L*R⁻¹*n^2 := by
      have h := mul_le_mul_of_nonneg_right hsqrt (mul_nonneg (mul_nonneg hK₁
        (inv_nonneg.mpr hR.le)) (sq_nonneg n))
      nlinarith only [h]
    exact hu.trans ((le_of_eq (by dsimp only [K₁]; ring)).trans hs)
  have h₂ : 3*‖QF‖*‖U‖*‖y‖≤K₂*Real.sqrt L*‖y‖*n^2 := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hQ (by norm_num : (0:ℝ)≤3)) hU
      (norm_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg y)).trans_eq (by dsimp only [K₂]; ring)
  have h₃ : 2*‖C QF-QF‖*‖X‖≤K₃*Real.sqrt L*R⁻¹*n^2 := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left htail (by norm_num : (0:ℝ)≤2)) hX
      (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [K₃]; ring)
  have h := pekarCorrection_electron_coefficient_bound_raw bF R hR L hL Γ y
  apply h.trans
  apply (add_le_add (add_le_add h₁ h₂) h₃).trans
  have hpoly : K₁*R⁻¹+K₂*‖y‖+K₃*R⁻¹≤(K₁+K₂+K₃)*(R⁻¹+‖y‖) := by
    nlinarith only [mul_nonneg hK₁ (norm_nonneg y),
      mul_nonneg hK₂ (inv_nonneg.mpr hR.le),mul_nonneg hK₃ (norm_nonneg y)]
  have hf := mul_le_mul_of_nonneg_right hpoly (mul_nonneg (Real.sqrt_nonneg L) (sq_nonneg n))
  change _≤(K₁+K₂+K₃)*Real.sqrt L*(R⁻¹+‖y‖)*n^2
  nlinarith only [hf]

end Spatial
