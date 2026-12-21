import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffResponseFieldSeries
import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffModeTranslationBounds

/-! Uniform phonon-translation bounds for the genuine cutoff response
field. The number-half translation of the input is retained explicitly. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
set_option maxHeartbeats 1000000
variable {J : Type*}

theorem pekarCutoffResponseFieldSeries_unitary
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (U : Spatial.Bosons.OneBoson ≃ₗᵢ[ℂ] Spatial.Bosons.OneBoson)
    (L : ℝ) (f : PekarPositiveCutoffModeIndex L → Spatial.Bosons.OneBoson)
    (hf : Summable (fun i => pekarCutoffResponseWeight L i.val * ‖f i‖^2))
    (u : PhononNumberFormGraph) :
    amplify volume (secondQuantization b U).toContinuousLinearEquiv.toContinuousLinearMap
      (pekarCutoffResponseFieldSeries L f u) =
      pekarCutoffResponseFieldSeries L (fun i => U (f i))
        (secondQuantizationNumberGraph b U u) := by
  have hs := (pekarCutoffResponseFieldSeries_hasSum L f hf u).mapL
    (amplify volume (secondQuantization b U).toContinuousLinearEquiv.toContinuousLinearMap)
  have ht : HasSum (fun i => tensorEmbedding volume (pekarCutoffResponseSingularVector L i)
      (pekarCutoffResponseFieldCoordinate L (fun i => U (f i))
        (secondQuantizationNumberGraph b U u) i))
      (amplify volume (secondQuantization b U).toContinuousLinearEquiv.toContinuousLinearMap
        (pekarCutoffResponseFieldSeries L f u)) := by
    simpa only [amplify_tensor,pekarCutoffResponseFieldCoordinate,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      map_smul,secondQuantization_field] using hs
  exact ht.tsum_eq.symm

theorem pekarCutoffTranslatedBasis_weighted_norm_summable (L : ℝ)
    (U : Spatial.Bosons.OneBoson ≃ₗᵢ[ℂ] Spatial.Bosons.OneBoson) :
    Summable (fun i : PekarPositiveCutoffModeIndex L =>
      pekarCutoffResponseWeight L i.val * ‖U (pekarCutoffComplexBasis L i.val)‖^2) := by
  simpa only [LinearIsometryEquiv.norm_map] using pekarCutoffBasis_weighted_norm_summable L

theorem pekarCutoffTranslatedBasis_weighted_norm_sum_le (L : ℝ)
    (U : Spatial.Bosons.OneBoson ≃ₗᵢ[ℂ] Spatial.Bosons.OneBoson) :
    (∑' i : PekarPositiveCutoffModeIndex L,
      pekarCutoffResponseWeight L i.val * ‖U (pekarCutoffComplexBasis L i.val)‖^2) ≤
        pekarResponseTraceBound := by
  simpa only [LinearIsometryEquiv.norm_map,(pekarCutoffComplexBasis L).orthonormal.norm_eq_one,
    one_pow,mul_one] using pekarCutoffPositiveResponseWeight_trace_le L

/-- The actual orthogonal response field has an O(sqrt(L)) translation
modulus plus the explicit number-half graph translation of its input. -/
theorem pekarCutoffResponseFieldSeries_translation_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      ∀ (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (y : Spatial.EuclideanSpace3)
        (u : PhononNumberFormGraph),
      ‖amplify volume (fockTranslation b y).toContinuousLinearEquiv.toContinuousLinearMap
        (pekarCutoffResponseFieldSeries L (fun i => pekarCutoffComplexBasis L i.val) u) -
          pekarCutoffResponseFieldSeries L (fun i => pekarCutoffComplexBasis L i.val) u‖ ≤
        C * (Real.sqrt L*‖y‖*‖u‖ +
          ‖secondQuantizationNumberGraph b (oneBosonTranslation y) u-u‖) := by
  obtain ⟨C,hC,hcolumns⟩ := pekarCutoffMode_translation_weighted_columns
  let K : ℝ := 2*Real.sqrt C+2*Real.sqrt pekarResponseTraceBound
  have hT := pekarResponseTraceBound_nonneg
  refine ⟨K,by dsimp [K]; positivity,fun L hL b y u => ?_⟩
  let f : PekarPositiveCutoffModeIndex L → Spatial.Bosons.OneBoson := fun i => pekarCutoffComplexBasis L i.val
  let g : PekarPositiveCutoffModeIndex L → Spatial.Bosons.OneBoson := fun i => oneBosonTranslation y (f i)
  let u' := secondQuantizationNumberGraph b (oneBosonTranslation y) u
  have hf := pekarCutoffBasis_weighted_norm_summable L
  have hg := pekarCutoffTranslatedBasis_weighted_norm_summable L (oneBosonTranslation y)
  have hd := hcolumns L hL y
  have hfirst := pekarCutoffResponseFieldSeries_norm_le L g hg (u'-u) hT
    (pekarCutoffTranslatedBasis_weighted_norm_sum_le L (oneBosonTranslation y))
  have hsecond := pekarCutoffResponseFieldSeries_norm_le L (fun i => g i-f i) hd.1 u
    (by positivity : 0 ≤ C*L*‖y‖^2) hd.2
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  have hsqrt : Real.sqrt (C*L*‖y‖^2) = Real.sqrt C*Real.sqrt L*‖y‖ := by
    rw [Real.sqrt_mul (mul_nonneg hC hL0), Real.sqrt_mul hC, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg y)]
  rw [hsqrt] at hsecond
  have he : amplify volume (fockTranslation b y).toContinuousLinearEquiv.toContinuousLinearMap
      (pekarCutoffResponseFieldSeries L f u) - pekarCutoffResponseFieldSeries L f u =
      pekarCutoffResponseFieldSeries L g (u'-u) +
        pekarCutoffResponseFieldSeries L (fun i => g i-f i) u := by
    rw [show (fockTranslation b y).toContinuousLinearEquiv.toContinuousLinearMap =
      (secondQuantization b (oneBosonTranslation y)).toContinuousLinearEquiv.toContinuousLinearMap from rfl,
      pekarCutoffResponseFieldSeries_unitary b (oneBosonTranslation y) L f hf u,
      pekarCutoffResponseFieldSeries_sub_vector L g hg,
      pekarCutoffResponseFieldSeries_sub_parameter L g f hg hf]
    dsimp only [g,u']
    abel
  change ‖amplify volume (fockTranslation b y).toContinuousLinearEquiv.toContinuousLinearMap
    (pekarCutoffResponseFieldSeries L f u)-pekarCutoffResponseFieldSeries L f u‖ ≤ _
  rw [he]
  have hbound := (norm_add_le _ _).trans (add_le_add hfirst hsecond)
  apply hbound.trans
  dsimp only [K,u']
  have hcross₁ : 0 ≤ (2*Real.sqrt C)*‖secondQuantizationNumberGraph b (oneBosonTranslation y) u-u‖ := by positivity
  have hcross₂ : 0 ≤ (2*Real.sqrt pekarResponseTraceBound)*(Real.sqrt L*‖y‖*‖u‖) := by positivity
  nlinarith

end Spatial.Analysis
