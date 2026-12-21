import ExcitationUpperBound.Analysis.WeakCoordinateProductRule
import ExcitationUpperBound.Analysis.Sobolev.SobolevWeakDerivatives
import ExcitationUpperBound.Analysis.CoordinateDerivativeWords
import ExcitationUpperBound.Analysis.CutoffDerivativeBounds

/-! Coefficient derivatives indexed by the existing Sobolev multiindices.
Only derivatives within the admitted order occur in the increment identity. -/
noncomputable section
open scoped ContDiff

namespace ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma directionWordDerivative_contDiff_infty {f : E → F} (hf : ContDiff ℝ ∞ f)
    (w : List E) : ContDiff ℝ ∞ (directionWordDerivative w f) := by
  induction w with
  | nil => exact hf
  | cons v w ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const
end ContDiff

namespace Spatial.Analysis

/-- The actual smooth coefficient derivative in the fixed canonical word. -/
def sobolevCoefficientDerivative {m : ℕ} (β : SobolevMultiIndex m)
    (b : Spatial.EuclideanSpace3 → ℂ) : Spatial.EuclideanSpace3 → ℂ :=
  coordinateWordDerivative β.word b

lemma contDiff_sobolevCoefficientDerivative {m : ℕ} (β : SobolevMultiIndex m)
    {b : Spatial.EuclideanSpace3 → ℂ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (sobolevCoefficientDerivative β b) :=
  hb.directionWordDerivative_contDiff_infty (β.word.map momentumAxis)

@[simp] lemma sobolevCoefficientDerivative_zero (m : ℕ) (b : Spatial.EuclideanSpace3 → ℂ) :
    sobolevCoefficientDerivative (SobolevMultiIndex.zero m) b = b := by
  simp [sobolevCoefficientDerivative, SobolevMultiIndex.zero, SobolevMultiIndex.word,
    coordinateWordDerivative, ContDiff.directionWordDerivative]

/-- Taking one further coordinate derivative agrees with incrementing its multiindex. -/
lemma coordinate_sobolevCoefficientDerivative {m : ℕ} (β : SobolevMultiIndex m)
    {b : Spatial.EuclideanSpace3 → ℂ} (hb : ContDiff ℝ ∞ b) (j : Fin 3)
    (horder : β.degree + 1 ≤ m) :
    coordinateCoefficientDerivative (sobolevCoefficientDerivative β b) j =
      sobolevCoefficientDerivative (β.increment j horder) b := by
  have hp : (β.increment j horder).word.Perm (j :: β.word) :=
    (β.word_increment_perm j horder).trans (by simpa using (List.perm_append_comm β.word [j]))
  have hf : ContDiff ℝ ((β.increment j horder).word.length : ℕ) b := hb.of_le (by simp)
  exact (coordinateWordDerivative_perm hp hf le_rfl).symm

/-- Bounds for actual cutoff coefficient derivatives, uniform in the radius,
with precisely the power required by their admitted order. -/
lemma spatialCutoff_sobolevCoefficientDerivative_bound {m : ℕ} (β : SobolevMultiIndex m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R > 0, ∀ x : Spatial.EuclideanSpace3,
      ‖sobolevCoefficientDerivative β (fun y => (spatialCutoff R y : ℂ)) x‖ ≤
        C * (R⁻¹) ^ β.degree := by
  obtain ⟨C, hC, hb⟩ := spatialCutoff_complex_word_bound β.degree
  exact ⟨C, hC, fun R hR x => hb R hR β.word β.word_length x⟩

end Spatial.Analysis
