import ExcitationUpperBound.Energy.Cross.CrossFieldKernel
import ExcitationUpperBound.Trial.Correction.CorrectionUniformSobolev
import ExcitationUpperBound.Trial.Electron.ElectronSobolevGraphTranslations

/-! The genuine mixed internal coefficient is the cutoff response energy.
The only errors are the explicit ultraviolet tail, electron translation
and removal of the compact electron cutoff. -/
noncomputable section
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial
open Analysis Bosons
variable {I : Type*} [Countable I]

def pekarCrossInternalCoefficient (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L) (M : ℝ) (hM : 0<M)
    (Γ : PhononNumberGraph) (y : Spatial.EuclideanSpace3) : ℂ :=
  ⟪pekarLocalizedSquareRootField bF pekarComplexInternalProjection R hR (-y) 0 M hM
      (numberGraphToFormGraph Γ),pekarSquareRootResponse bF L hL Γ⟫_ℂ

theorem pekarCrossInternalCoefficient_equal_cutoff
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) (y : Spatial.EuclideanSpace3) :
    pekarCrossInternalCoefficient bF R hR L hL L hL Γ y=
      ⟪pekarCorrectionPhysicalField L hL Γ,electronTranslationL2 y
        ((pekarCorrectionPhysicalSobolev bF R hR L hL Γ).val (SobolevMultiIndex.zero 1))⟫_ℂ := by
  have hp := pekarCorrectionPhysicalField_eq_parts L hL Γ
  rw [numberGraphFormInclusion_apply] at hp
  have hleft : pekarLocalizedSquareRootField bF pekarComplexInternalProjection R hR (-y) 0 L hL
      (numberGraphToFormGraph Γ)=electronOperatorAmplification bF
        (pekarLocalizedSquareRootOperator R hR (-y)) (pekarCorrectionPhysicalField L hL Γ) := by
    rw [hp]
    rfl
  rw [pekarCrossInternalCoefficient,hleft,pekarSquareRootResponse,pekarCorrectionPhysicalSobolev_value_cutoff]
  have h := pekarTranslatedCorrection_pairing_squareRoot bF (ContinuousLinearMap.id ℂ Spatial.Bosons.BosonicFockSpace)
    R hR y (pekarCorrectionPhysicalField L hL Γ) (pekarCorrectionPhysicalField L hL Γ)
  have hid (F : Spatial.Bosons.ElectronPhononSpace) :
      (ContinuousLinearMap.id ℂ Spatial.Bosons.BosonicFockSpace).compLpL 2 volume F=F := by
    apply Lp.ext
    exact (ContinuousLinearMap.id ℂ Spatial.Bosons.BosonicFockSpace).coeFn_compLpL F
  rw [hid,hid] at h
  exact h.symm

def pekarCrossCoefficientConstant : ℝ :=
  pekarLocalizedSquareRootFieldConstant pekarComplexInternalProjection*Real.sqrt pekarResponseTraceBound+
    3*pekarCutoffFieldNormConstant*pekarLocalizedCorrectionBound+
    (pekarCutoffFieldNormConstant*‖pekarPositionWeighted‖)*
      (‖pekarReducedInverseSquareRoot pekarCenteredMinimizer pekarCenteredMinimizer_mass
        pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
        pekarHessianRealProfile_pos pekarHessianRealProfile_ae‖*Real.sqrt pekarResponseTraceBound)

theorem pekarCrossCoefficientConstant_nonneg : 0≤pekarCrossCoefficientConstant := by
  unfold pekarCrossCoefficientConstant
  positivity [pekarLocalizedSquareRootFieldConstant_nonneg pekarComplexInternalProjection,
    pekarCutoffFieldNormConstant_nonneg,pekarLocalizedCorrectionBound_nonneg]

/-- Uniform exact coefficient estimate, before multiplication by a Gaussian. -/
theorem pekarCrossInternalCoefficient_bound
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0<R) (hR1 : 1≤R) (L : ℝ) (hL : 0<L)
    (M : ℝ) (hM : 0<M) (hLM : L≤M) (Γ : PhononNumberGraph) (y : Spatial.EuclideanSpace3) :
    ‖pekarCrossInternalCoefficient bF R hR L hL M hM Γ y-
      (((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis L)
        (pekarCutoffResponseWeight L) (numberGraphToFormGraph Γ):ℝ):ℂ)‖≤
      pekarCrossCoefficientConstant*(1/Real.sqrt L+Real.sqrt L*(R⁻¹+‖y‖))*
        ‖numberGraphToFormGraph Γ‖^2 := by
  let N := ‖numberGraphToFormGraph Γ‖
  let U := pekarCorrectionPhysicalSobolev bF R hR L hL Γ
  let Z := pekarCorrectionPhysicalField L hL Γ
  let c : ℂ := (((1/4:ℝ)*weightedFieldEnergy (pekarCutoffComplexBasis L)
    (pekarCutoffResponseWeight L) (numberGraphToFormGraph Γ):ℝ):ℂ)
  let A := pekarLocalizedSquareRootFieldConstant pekarComplexInternalProjection*Real.sqrt pekarResponseTraceBound
  let B := 3*pekarCutoffFieldNormConstant*pekarLocalizedCorrectionBound
  let D := (pekarCutoffFieldNormConstant*‖pekarPositionWeighted‖)*
    (‖pekarReducedInverseSquareRoot pekarCenteredMinimizer pekarCenteredMinimizer_mass
      pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
      pekarHessianRealProfile_pos pekarHessianRealProfile_ae‖*Real.sqrt pekarResponseTraceBound)
  have hA : 0≤A := by dsimp only [A]; positivity [pekarLocalizedSquareRootFieldConstant_nonneg pekarComplexInternalProjection]
  have hB : 0≤B := by dsimp only [B]; positivity [pekarCutoffFieldNormConstant_nonneg,pekarLocalizedCorrectionBound_nonneg]
  have hD : 0≤D := by dsimp only [D]; positivity [pekarCutoffFieldNormConstant_nonneg]
  have htail : ‖pekarCrossInternalCoefficient bF R hR L hL M hM Γ y-
      pekarCrossInternalCoefficient bF R hR L hL L hL Γ y‖≤A/Real.sqrt L*N^2 := by
    rw [pekarCrossInternalCoefficient,pekarCrossInternalCoefficient,← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul
      (pekarLocalizedSquareRootField_cutoff_difference bF pekarComplexInternalProjection R hR hR1 (-y) 0
        L M hL hM hLM (numberGraphToFormGraph Γ))
      (pekarCorrectionSquareRootField_norm bF L hL Γ) (norm_nonneg _)
      (by positivity [pekarLocalizedSquareRootFieldConstant_nonneg pekarComplexInternalProjection])).trans_eq
      (by dsimp only [A,N]; ring))
  have htranslate : ‖⟪Z,electronTranslationL2 y (U.val (SobolevMultiIndex.zero 1))⟫_ℂ-
      ⟪Z,U.val (SobolevMultiIndex.zero 1)⟫_ℂ‖≤B*Real.sqrt L*‖y‖*N^2 := by
    rw [← inner_sub_right]
    have hu := (residualElectronSobolev_translation_norm_sub_le bF U y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pekarCorrectionPhysicalSobolev_uniform_norm bF R hR hR1 L hL Γ)
        (by norm_num : (0:ℝ)≤3)) (norm_nonneg y))
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul (pekarCorrectionPhysicalField_norm L hL Γ) hu
      (norm_nonneg _) (by positivity [pekarCutoffFieldNormConstant_nonneg])).trans_eq
      (by dsimp only [B,N]; ring))
  have hzero := pekarCorrection_cross_coefficient bF R hR L hL Γ
  have hcoeff : ‖pekarCrossInternalCoefficient bF R hR L hL L hL Γ y-c‖≤
      B*Real.sqrt L*‖y‖*N^2+D*(Real.sqrt L/R)*N^2 := by
    rw [pekarCrossInternalCoefficient_equal_cutoff]
    exact (norm_sub_le_norm_sub_add_norm_sub _ ⟪Z,U.val (SobolevMultiIndex.zero 1)⟫_ℂ c).trans
      (add_le_add htranslate hzero)
  have h := (norm_sub_le_norm_sub_add_norm_sub
    (pekarCrossInternalCoefficient bF R hR L hL M hM Γ y)
    (pekarCrossInternalCoefficient bF R hR L hL L hL Γ y) c).trans (add_le_add htail hcoeff)
  apply h.trans
  change _≤(A+B+D)*(1/Real.sqrt L+Real.sqrt L*(R⁻¹+‖y‖))*N^2
  have hcoef : A/Real.sqrt L+B*Real.sqrt L*‖y‖+D*(Real.sqrt L/R)≤
      (A+B+D)*(1/Real.sqrt L+Real.sqrt L*(R⁻¹+‖y‖)) := by
    have h₁ : A≤A+B+D := by linarith
    have h₂ : B≤A+B+D := by linarith
    have h₃ : D≤A+B+D := by linarith
    have h := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right h₁ (by positivity : 0≤1/Real.sqrt L))
      (mul_le_mul_of_nonneg_right h₂ (by positivity : 0≤Real.sqrt L*‖y‖)))
      (mul_le_mul_of_nonneg_right h₃ (by positivity : 0≤Real.sqrt L/R))
    convert h using 1 <;> ring
  convert (mul_le_mul_of_nonneg_right hcoef (sq_nonneg N)) using 1 <;> ring

end Spatial
