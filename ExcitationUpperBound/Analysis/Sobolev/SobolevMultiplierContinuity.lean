import ExcitationUpperBound.Analysis.Sobolev.SobolevMultiplication
import ExcitationUpperBound.Analysis.Sobolev.SobolevMollification
import ExcitationUpperBound.Analysis.CompactTestMultipliers
import ExcitationUpperBound.Analysis.Sobolev.SobolevCompactTests
import ExcitationUpperBound.Analysis.Sobolev.SobolevCompactMollification

/-! Continuity of the existing finite-coordinate Sobolev multiplier.
This is the actual coefficient action needed for local quotient/core limits. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology
namespace Spatial.Analysis

variable {m : ℕ}

lemma continuous_sobolevMultiplication (b : Spatial.EuclideanSpace3 → ℂ)
    (hb : ContDiff ℝ ∞ b) (C : SobolevMultiIndex m → ℝ)
    (hC : ∀ γ : SobolevMultiIndex m, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖sobolevCoefficientDerivative γ b x‖ ≤ C γ) :
    Continuous (sobolevMultiplication b hb C hC) := by
  have hcoord (β : SobolevMultiIndex m) :
      Continuous (fun g : SobolevWeakSpace m => sobolevProductCoordinate β b hb C hC g.val) := by
    unfold sobolevProductCoordinate
    refine continuous_finsetSum _ ?_
    intro γ _
    let M : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
      boundedMultiplier (E := ℂ) (μ := (volume : Measure Spatial.EuclideanSpace3))
        (sobolevCoefficientDerivative γ b)
        (contDiff_sobolevCoefficientDerivative γ hb).continuous.measurable (hC γ)
    simpa only [Function.comp_def, Pi.smul_def, sobolevCoordinateCLM_apply] using
      (M.continuous.comp (sobolevCoordinateCLM m (β.subIndex γ)).continuous).const_smul (β.chooseCoeff γ)
  have hA : Continuous (fun g : SobolevWeakSpace m => sobolevProductAmbient b hb C hC g.val) := by
    simpa only [sobolevProductAmbient, Function.comp_def] using
      (PiLp.continuous_toLp 2 (fun _ : SobolevMultiIndex m => Spatial.OnePhonon)).comp
        (continuous_pi hcoord)
  exact hA.subtype_mk (fun g => sobolevProductAmbient_mem b hb C hC g.property)

lemma sobolevMultiplication_tendsto (b : Spatial.EuclideanSpace3 → ℂ)
    (hb : ContDiff ℝ ∞ b) (C : SobolevMultiIndex m → ℝ)
    (hC : ∀ γ : SobolevMultiIndex m, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖sobolevCoefficientDerivative γ b x‖ ≤ C γ)
    (g : SobolevWeakSpace m) (f : ℕ → SobolevWeakSpace m)
    (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => sobolevMultiplication b hb C hC (f n)) atTop
      (𝓝 (sobolevMultiplication b hb C hC g)) :=
  ((continuous_sobolevMultiplication b hb C hC).tendsto g).comp hf

/-- On compact tests the existing graph multiplier is the existing compact
smooth product, by uniqueness of every graph's zeroth coordinate. -/
lemma sobolevMultiplication_compactTest (b : Spatial.EuclideanSpace3 → ℂ)
    (hb : ContDiff ℝ ∞ b) (C : SobolevMultiIndex m → ℝ)
    (hC : ∀ γ : SobolevMultiIndex m, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖sobolevCoefficientDerivative γ b x‖ ≤ C γ) (φ : CompactSchwartzTest) :
    sobolevMultiplication b hb C hC (compactTestToSobolev m φ) =
      compactTestToSobolev m (CompactSchwartzTest.mulSmooth b hb φ) := by
  apply sobolevWeakSpace_zeroth_injective m
  change (sobolevMultiplication b hb C hC (compactTestToSobolev m φ)).val (SobolevMultiIndex.zero m) =
    (compactTestToSobolev m (CompactSchwartzTest.mulSmooth b hb φ)).val (SobolevMultiIndex.zero m)
  rw [sobolevMultiplication_zeroth]
  simp only [compactTestToSobolev_zeroth]
  have hC0 : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖b x‖ ≤ C (SobolevMultiIndex.zero m) := by
    simpa only [sobolevCoefficientDerivative_zero] using hC (SobolevMultiIndex.zero m)
  exact (CompactSchwartzTest.toLp_mulSmooth b hb hC0 φ).symm

end Spatial.Analysis
