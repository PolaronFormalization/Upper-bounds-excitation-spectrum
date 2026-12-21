import ExcitationUpperBound.Trial.Translation.TranslationModeField
import ExcitationUpperBound.Trial.Correction.CorrectionUniformSobolev
import ExcitationUpperBound.Trial.Electron.ElectronSobolevGraphTranslations

/-! The actual scalar coefficient of each translation-mode mixed term.
Electron translation is estimated on the proved H¹ correction, keeping
the ultraviolet cutoff out of the constant. -/

noncomputable section
set_option maxHeartbeats 700000
namespace Spatial
open MeasureTheory Bosons Analysis
open scoped InnerProductSpace
variable {I : Type*} [Countable I]
local notation "emb" => numberDomainEmbedding (1/2) (by norm_num)
local notation "S" => pekarReducedInverseSquareRoot pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae

theorem pekarLocalizedSquareRootOperator_apply_norm (R : ℝ) (hR : 0<R)
    (y : Spatial.EuclideanSpace3) (q : OnePhonon) :
    ‖pekarLocalizedSquareRootOperator R hR y q‖≤‖S‖*‖q‖ := by
  change ‖S (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR
    (lpTranslation 2 (-y) q))‖≤_
  apply ((S).le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg S)
  rw [spatialCutoffDerivativeMultiplier_zero]
  exact (norm_cutoffLp_le 2 R _).trans_eq ((lpTranslation 2 (-y)).norm_map q)

def pekarTranslationModeCrossCoefficient (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L) (M : ℝ)
    (Γ : PhononNumberGraph) (j : Fin 3) (y : Spatial.EuclideanSpace3) : ℂ :=
  ⟪tensorEmbedding volume (pekarTranslationModeCutoffCoefficient M j)
      (numberDomainEmbedding 1 zero_le_one Γ),
    electronTranslationL2 y ((pekarCorrectionPhysicalSobolev bF R hR L hL Γ).val
      (SobolevMultiIndex.zero 1))⟫_ℂ

theorem pekarTranslationModeCrossCoefficient_squareRoot
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L) (M : ℝ)
    (Γ : PhononNumberGraph) (j : Fin 3) (y : Spatial.EuclideanSpace3) :
    pekarTranslationModeCrossCoefficient bF R hR L hL M Γ j y=
      ⟪tensorEmbedding volume
        (pekarLocalizedSquareRootOperator R hR (-y) (pekarTranslationModeCutoffCoefficient M j))
        (numberDomainEmbedding 1 zero_le_one Γ),pekarSquareRootResponse bF L hL Γ⟫_ℂ := by
  rw [pekarTranslationModeCrossCoefficient,pekarCorrectionPhysicalSobolev_value_cutoff]
  have h := pekarTranslatedCorrection_pairing_squareRoot bF
    (ContinuousLinearMap.id ℂ Spatial.Bosons.BosonicFockSpace) R hR y
    (tensorEmbedding volume (pekarTranslationModeCutoffCoefficient M j)
      (numberDomainEmbedding 1 zero_le_one Γ)) (pekarCorrectionPhysicalField L hL Γ)
  have hid (F : Spatial.Bosons.ElectronPhononSpace) :
      (ContinuousLinearMap.id ℂ Spatial.Bosons.BosonicFockSpace).compLpL 2 volume F=F := by
    apply Lp.ext
    exact (ContinuousLinearMap.id ℂ Spatial.Bosons.BosonicFockSpace).coeFn_compLpL F
  simpa only [hid,electronOperatorAmplification_tensor,pekarSquareRootResponse] using h

def pekarTranslationCrossCoefficientBound : ℝ :=
  pekarTranslationModeCoefficientBound*pekarLocalizedCorrectionBound

theorem pekarTranslationCrossCoefficientBound_nonneg : 0≤pekarTranslationCrossCoefficientBound :=
  mul_nonneg pekarTranslationModeCoefficientBound_nonneg pekarLocalizedCorrectionBound_nonneg

theorem pekarTranslationModeCrossCoefficient_norm
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0<R) (hR1 : 1≤R) (L : ℝ) (hL : 0<L) (M : ℝ)
    (Γ : PhononNumberGraph) (j : Fin 3) (y : Spatial.EuclideanSpace3) :
    ‖pekarTranslationModeCrossCoefficient bF R hR L hL M Γ j y‖≤
      pekarTranslationCrossCoefficientBound*‖numberGraphToFormGraph Γ‖^2 := by
  have hΓ : ‖numberDomainEmbedding 1 zero_le_one Γ‖≤‖numberGraphToFormGraph Γ‖ := by
    rw [←numberGraphToFormGraph_embedding]
    exact numberDomainEmbedding_norm (1/2) (by norm_num) _
  have hleft : ‖tensorEmbedding volume (pekarTranslationModeCutoffCoefficient M j)
      (numberDomainEmbedding 1 zero_le_one Γ)‖≤
      pekarTranslationModeCoefficientBound*‖numberGraphToFormGraph Γ‖ := by
    rw [tensorEmbedding_apply,simpleTensor_norm]
    exact mul_le_mul (pekarTranslationModeCutoffCoefficient_norm M j) hΓ
      (norm_nonneg _) pekarTranslationModeCoefficientBound_nonneg
  have hright : ‖electronTranslationL2 y ((pekarCorrectionPhysicalSobolev bF R hR L hL Γ).val
      (SobolevMultiIndex.zero 1))‖≤pekarLocalizedCorrectionBound*‖numberGraphToFormGraph Γ‖ := by
    rw [LinearIsometry.norm_map]
    exact (PiLp.norm_apply_le (pekarCorrectionPhysicalSobolev bF R hR L hL Γ).val _).trans
      (pekarCorrectionPhysicalSobolev_uniform_norm bF R hR hR1 L hL Γ)
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul hleft hright (norm_nonneg _)
    (by positivity [pekarTranslationModeCoefficientBound_nonneg])).trans_eq
      (by unfold pekarTranslationCrossCoefficientBound; ring))

/-- The electron freezing costs only |y|, uniformly in all ultraviolet cutoffs. -/
theorem pekarTranslationModeCrossCoefficient_sub_zero
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (R : ℝ) (hR : 0<R) (hR1 : 1≤R) (L : ℝ) (hL : 0<L) (M : ℝ)
    (Γ : PhononNumberGraph) (j : Fin 3) (y : Spatial.EuclideanSpace3) :
    ‖pekarTranslationModeCrossCoefficient bF R hR L hL M Γ j y-
      pekarTranslationModeCrossCoefficient bF R hR L hL M Γ j 0‖≤
      3*pekarTranslationCrossCoefficientBound*‖y‖*‖numberGraphToFormGraph Γ‖^2 := by
  have hΓ : ‖numberDomainEmbedding 1 zero_le_one Γ‖≤‖numberGraphToFormGraph Γ‖ := by
    rw [←numberGraphToFormGraph_embedding]
    exact numberDomainEmbedding_norm (1/2) (by norm_num) _
  have hleft : ‖tensorEmbedding volume (pekarTranslationModeCutoffCoefficient M j)
      (numberDomainEmbedding 1 zero_le_one Γ)‖≤
      pekarTranslationModeCoefficientBound*‖numberGraphToFormGraph Γ‖ := by
    rw [tensorEmbedding_apply,simpleTensor_norm]
    exact mul_le_mul (pekarTranslationModeCutoffCoefficient_norm M j) hΓ
      (norm_nonneg _) pekarTranslationModeCoefficientBound_nonneg
  rw [pekarTranslationModeCrossCoefficient,pekarTranslationModeCrossCoefficient,
    electronTranslationL2_zero,←inner_sub_right]
  apply (norm_inner_le_norm _ _).trans
  have ht := residualElectronSobolev_translation_norm_sub_le bF
    (pekarCorrectionPhysicalSobolev bF R hR L hL Γ) y
  have hright := ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pekarCorrectionPhysicalSobolev_uniform_norm bF R hR hR1 L hL Γ)
      (by norm_num : (0:ℝ)≤3)) (norm_nonneg y))
  exact (mul_le_mul hleft hright (norm_nonneg _) (by positivity
    [pekarTranslationModeCoefficientBound_nonneg])).trans_eq
      (by unfold pekarTranslationCrossCoefficientBound; ring)

end Spatial
