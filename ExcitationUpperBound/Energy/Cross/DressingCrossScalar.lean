import ExcitationUpperBound.Trial.Translation.TranslationModeCrossCoefficient
import ExcitationUpperBound.Trial.Electron.ElectronAutocorrelation
import ExcitationUpperBound.Trial.EnergyCoefficientBounds
import ExcitationUpperBound.Pekar.Translations.TranslatedElectronEnvelope
import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffMomentTails

/-! The scalar reduced-inverse cancellation in the constant-dressing
mixed term. The square root annihilates the actual Pekar electron, so
the localized translated factor gains |y|+R⁻¹. -/

noncomputable section
set_option maxHeartbeats 700000
namespace Spatial
open MeasureTheory Bosons Analysis
open scoped InnerProductSpace
local notation "ψ" => pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)
local notation "S" => pekarReducedInverseSquareRoot pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae
local notation "T" => pekarReducedInverseSquareRootH1 pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae

theorem pekarReducedInverseSquareRoot_ground_zero : S ψ=0 := by
  apply ext_inner_left ℂ
  intro f
  rw [inner_zero_right]
  have hs := (pekarReducedInverseSquareRoot_isPositive pekarCenteredMinimizer
    pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
    pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae).isSymmetric f ψ
  change ⟪S f,ψ⟫_ℂ=⟪f,S ψ⟫_ℂ at hs
  rw [←hs]
  have ho := (mem_pekarElectronOrthogonal pekarCenteredMinimizer (T f)).mp
    (pekarReducedInverseSquareRootH1_orthogonal pekarCenteredMinimizer
      pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
      pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae f)
  rwa [pekarReducedInverseSquareRootH1_zeroth_apply] at ho

def pekarDressingCrossScalar (R : ℝ) (hR : 0<R) (y : Spatial.EuclideanSpace3) : OnePhonon :=
  pekarLocalizedSquareRootOperator R hR (-y) ψ

def pekarDressingCrossScalarBound : ℝ :=
  ‖S‖*(pekarElectronTranslationConstant+‖pekarPositionWeighted‖)

theorem pekarDressingCrossScalarBound_nonneg : 0≤pekarDressingCrossScalarBound := by
  unfold pekarDressingCrossScalarBound
  positivity [pekarElectronTranslationConstant_nonneg]

theorem pekarDressingCrossScalar_norm (R : ℝ) (hR : 0<R) (y : Spatial.EuclideanSpace3) :
    ‖pekarDressingCrossScalar R hR y‖≤pekarDressingCrossScalarBound*(‖y‖+R⁻¹) := by
  let C:=spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR
  let v:=lpTranslation 2 y ψ
  have ht : ‖v-ψ‖≤pekarElectronTranslationConstant*‖y‖ := by
    have h:=lpTranslation_sobolev_norm_sub_le pekarCenteredMinimizer y
    exact h.trans_eq (by unfold pekarElectronTranslationConstant;ring)
  have hcut : ‖C ψ-ψ‖≤R⁻¹*‖pekarPositionWeighted‖ := pekarCenteredMinimizer_cutoff_tail R hR
  have hC (q : OnePhonon) : ‖C q‖≤‖q‖ := by
    dsimp only [C]
    rw [spatialCutoffDerivativeMultiplier_zero]
    exact norm_cutoffLp_le 2 R q
  have hd : ‖C v-ψ‖≤pekarElectronTranslationConstant*‖y‖+R⁻¹*‖pekarPositionWeighted‖ := by
    have he : C v-ψ=C (v-ψ)+(C ψ-ψ) := by rw [map_sub];abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add ((hC _).trans ht) hcut)
  have he : pekarDressingCrossScalar R hR y=S (C v-ψ) := by
    rw [map_sub,pekarReducedInverseSquareRoot_ground_zero,sub_zero]
    simp only [pekarDressingCrossScalar,pekarLocalizedSquareRootOperator,
      ContinuousLinearMap.comp_apply,neg_neg,C,v]
    rfl
  rw [he]
  apply ((S).le_opNorm _).trans
  apply (mul_le_mul_of_nonneg_left hd (norm_nonneg S)).trans
  unfold pekarDressingCrossScalarBound
  nlinarith only [mul_nonneg (norm_nonneg S)
    (mul_nonneg pekarElectronTranslationConstant_nonneg (inv_nonneg.mpr hR.le)),
    mul_nonneg (norm_nonneg S) (mul_nonneg (norm_nonneg pekarPositionWeighted) (norm_nonneg y))]

theorem pekarDressingCrossScalar_exponential_envelope :
    ∃ C : ℝ,0≤C ∧ ∀ (R : ℝ) (hR : 0<R),1≤R → ∀ y : Spatial.EuclideanSpace3,
      ‖pekarDressingCrossScalar R hR y‖≤
        C*Real.exp (pekarElectronDecayRate*R)*Real.exp (-(pekarElectronDecayRate/2)*‖y‖) := by
  obtain ⟨C,hC,h⟩ := pekarTranslatedCutoffElectron_exponential_envelope
  refine ⟨‖S‖*C,mul_nonneg (norm_nonneg S) hC,fun R hR hR1 y => ?_⟩
  have he : pekarDressingCrossScalar R hR y=
      S ((pekarTranslatedCutoffElectron R hR y).val (SobolevMultiIndex.zero 1)) := by
    change S (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR
      (lpTranslation 2 (- -y) ψ))=_
    rw [neg_neg]
    congr 1
    rw [pekarTranslatedCutoffElectron,sobolevCutoffOperator_apply,sobolevCutoff_zeroth,
      sobolevTranslation_zeroth,spatialCutoffDerivativeMultiplier_zero]
  rw [he]
  exact ((S).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (pekarTranslatedCutoffElectron R hR y).val _).trans
      (h R hR hR1 y)) (norm_nonneg S)).trans_eq (by ring))

def pekarDressedFieldNormBound : ℝ := ‖pekarChosenField‖+1

theorem pekarDressedFieldNormBound_nonneg : 0≤pekarDressedFieldNormBound := by
  unfold pekarDressedFieldNormBound
  positivity

theorem momentumDressedPekarField_physical_norm {α : ℝ} (hα : 1≤α)
    (P : Spatial.EuclideanSpace3) (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α) :
    ‖momentumDressedPekarField α P‖≤pekarDressedFieldNormBound := by
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  rw [momentumDressedPekarField]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Complex.norm_I,one_mul,norm_hessianRealFieldInclusion]
  exact add_le_add le_rfl ((pekarMomentumCorrection_physical_norm hα0 P hP).trans
    ((inv_le_one₀ hα0).mpr hα))

end Spatial
