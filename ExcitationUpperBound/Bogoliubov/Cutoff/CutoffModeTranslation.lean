import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffModeMomentum
import ExcitationUpperBound.Pekar.Orbit.OrbitL2TranslationDerivative
import StrongCoupling.Spatial.Fourier.PhononMomentum

/-! Actual one-particle translation derivatives for every selected positive
cutoff mode and their uniform response-weighted bounds. -/
noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

def pekarCutoffModeTranslationDerivative (L : ℝ) (i : PekarPositiveCutoffModeIndex L)
    (j : Fin 3) : Spatial.OnePhonon :=
  -(pekarCutoffModeSobolev L i).val (sobolevFirstIndex j)

theorem pekarCutoffModeTranslation_hasDerivAt (L : ℝ) (i : PekarPositiveCutoffModeIndex L)
    (j : Fin 3) :
    HasDerivAt (fun t : ℝ => oneBosonTranslation (t • EuclideanSpace.single j (1:ℝ))
      (pekarCutoffComplexBasis L i.val)) (pekarCutoffModeTranslationDerivative L i j) 0 := by
  simpa only [zero_add, lpTranslation_zero, pekarCutoffModeSobolev_zeroth,
    oneBosonTranslation_apply, momentumAxis, pekarCutoffModeTranslationDerivative] using
    lpTranslation_sobolev_axis_hasDerivAt (pekarCutoffModeSobolev L i) j 0

theorem pekarCutoffModeTranslationDerivative_norm (L : ℝ)
    (i : PekarPositiveCutoffModeIndex L) (j : Fin 3) :
    ‖pekarCutoffModeTranslationDerivative L i j‖ ≤ ‖pekarCutoffModeSobolev L i‖ := by
  rw [pekarCutoffModeTranslationDerivative, norm_neg]
  exact PiLp.norm_apply_le (pekarCutoffModeSobolev L i).val (sobolevFirstIndex j)

theorem pekarCutoffModeTranslationDerivative_weighted_finite :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      ∀ (s : Finset (PekarPositiveCutoffModeIndex L)) (j : Fin 3),
        (∑ i ∈ s, pekarCutoffResponseWeight L i.val *
          ‖pekarCutoffModeTranslationDerivative L i j‖^2) ≤ C*L := by
  obtain ⟨C,hC,h⟩ := pekarCutoffModeSobolev_weighted_columns
  refine ⟨C,hC,fun L hL s j => ?_⟩
  refine (Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (pekarCutoffModeTranslationDerivative_norm L i j) 2)
      i.property.le)).trans ?_
  exact ((h L hL).1.sum_le_tsum s
    (fun i _ => mul_nonneg i.property.le (sq_nonneg _))).trans (h L hL).2

end Spatial.Analysis
