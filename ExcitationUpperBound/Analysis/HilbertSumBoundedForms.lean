import StrongCoupling.Spatial.Analysis.MixedForms
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder
noncomputable section
open scoped InnerProductSpace ENNReal
namespace Spatial.Analysis
variable {J E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Componentwise amplification in the existing Hilbert sum, for an
arbitrary residual basis index (no countability or separability assumption). -/
def hilbertSumMap (A : E →L[ℂ] F) : lp (fun _ : J => E) 2 →L[ℂ] lp (fun _ : J => F) 2 :=
  lp.mapCLM 2 (fun _ => A) (norm_nonneg A) (fun _ => le_rfl)

@[simp] lemma hilbertSumMap_apply (A : E →L[ℂ] F) (U : lp (fun _ : J => E) 2) (j : J) :
    hilbertSumMap A U j=A (U j) := rfl

/-- The existing form is amplified by its Riesz operator on the original
Hilbert sum, rather than by a new completion or an assumed tensor form. -/
def hilbertSumBoundedForm (B : BoundedForm E) : BoundedForm (lp (fun _ : J => E) 2) :=
  (InnerProductSpace.toDual ℂ (lp (fun _ : J => E) 2)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (hilbertSumMap (InnerProductSpace.continuousLinearMapOfBilin B))

/-- Exact absolutely convergent component series. -/
theorem hilbertSumBoundedForm_hasSum (B : BoundedForm E) (U V : lp (fun _ : J => E) 2) :
    HasSum (fun j => B (U j) (V j)) (hilbertSumBoundedForm B U V) := by
  change HasSum (fun j => B (U j) (V j))
    (inner ℂ (hilbertSumMap (InnerProductSpace.continuousLinearMapOfBilin B) U) V)
  have h := lp.hasSum_inner (𝕜 := ℂ) (hilbertSumMap (InnerProductSpace.continuousLinearMapOfBilin B) U) V
  simpa only [hilbertSumMap_apply,InnerProductSpace.continuousLinearMapOfBilin_apply] using h

theorem hilbertSumBoundedForm_summable_norm (B : BoundedForm E) (U V : lp (fun _ : J => E) 2) :
    Summable (fun j => ‖B (U j) (V j)‖) :=
  (hilbertSumBoundedForm_hasSum B U V).summable.norm

/-- Exact number/ambient norm series for every lifted graph map. -/
theorem hilbertSumMap_norm_sq_hasSum (A : E →L[ℂ] F) (U : lp (fun _ : J => E) 2) :
    HasSum (fun j => ‖A (U j)‖^2) (‖hilbertSumMap A U‖^2) := by
  simpa only [hilbertSumMap_apply,ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) (hilbertSumMap A U)

end Spatial.Analysis
