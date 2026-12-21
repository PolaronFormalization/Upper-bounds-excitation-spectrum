import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffModeTranslation
import ExcitationUpperBound.Analysis.Sobolev.SobolevTranslationLipschitz

/-! Translation differences of all positive cutoff modes, with their
actual response weights. This is the phonon-translation estimate needed
for the reduced-inverse correction, summed before taking square roots. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

theorem pekarCutoffMode_translation_norm_sub_le (L : ℝ)
    (i : PekarPositiveCutoffModeIndex L) (y : Spatial.EuclideanSpace3) :
    ‖oneBosonTranslation y (pekarCutoffComplexBasis L i.val)-pekarCutoffComplexBasis L i.val‖ ≤
      3*‖pekarCutoffModeSobolev L i‖*‖y‖ := by
  rw [oneBosonTranslation_apply, ← pekarCutoffModeSobolev_zeroth L i]
  apply (lpTranslation_sobolev_norm_sub_le (pekarCutoffModeSobolev L i) y).trans
  have hsum : (∑ j : Fin 3, ‖(pekarCutoffModeSobolev L i).val (sobolevFirstIndex j)‖) ≤
      3*‖pekarCutoffModeSobolev L i‖ := by
    calc
      _ ≤ ∑ _j : Fin 3, ‖pekarCutoffModeSobolev L i‖ := by
        apply Finset.sum_le_sum
        intro j hj
        exact PiLp.norm_apply_le (pekarCutoffModeSobolev L i).val (sobolevFirstIndex j)
      _ = _ := by simp
  exact mul_le_mul_of_nonneg_right hsum (norm_nonneg y)

theorem pekarCutoffMode_translation_weighted_columns :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ y : Spatial.EuclideanSpace3,
      Summable (fun i : PekarPositiveCutoffModeIndex L => pekarCutoffResponseWeight L i.val *
        ‖oneBosonTranslation y (pekarCutoffComplexBasis L i.val)-pekarCutoffComplexBasis L i.val‖^2) ∧
      (∑' i : PekarPositiveCutoffModeIndex L, pekarCutoffResponseWeight L i.val *
        ‖oneBosonTranslation y (pekarCutoffComplexBasis L i.val)-pekarCutoffComplexBasis L i.val‖^2) ≤
          C*L*‖y‖^2 := by
  obtain ⟨C,hC,h⟩ := pekarCutoffModeSobolev_weighted_columns
  refine ⟨9*C,by positivity,fun L hL y => ?_⟩
  have hb := h L hL
  have hpoint (i : PekarPositiveCutoffModeIndex L) :
      pekarCutoffResponseWeight L i.val *
        ‖oneBosonTranslation y (pekarCutoffComplexBasis L i.val)-pekarCutoffComplexBasis L i.val‖^2 ≤
      (pekarCutoffResponseWeight L i.val * ‖pekarCutoffModeSobolev L i‖^2)*(9*‖y‖^2) := by
    have ht := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 3*‖pekarCutoffModeSobolev L i‖*‖y‖)).mpr
      (pekarCutoffMode_translation_norm_sub_le L i y)
    exact (mul_le_mul_of_nonneg_left ht i.property.le).trans_eq (by ring)
  have hs := Summable.of_nonneg_of_le (fun i => mul_nonneg i.property.le (sq_nonneg _))
    hpoint (hb.1.mul_right (9*‖y‖^2))
  refine ⟨hs,(hs.tsum_le_tsum hpoint (hb.1.mul_right (9*‖y‖^2))).trans ?_⟩
  rw [tsum_mul_right]
  exact (mul_le_mul_of_nonneg_right hb.2 (by positivity)).trans_eq (by ring)

end Spatial.Analysis
