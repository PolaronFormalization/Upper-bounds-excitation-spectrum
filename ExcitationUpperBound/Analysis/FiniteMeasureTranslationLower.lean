import ExcitationUpperBound.Analysis.FiniteMeasureTranslationDistance
import Mathlib.MeasureTheory.Integral.Bochner.Set
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

/-- A nonnegative translation increment on a set of positive mass detects the
original shared-budget BL distance. Integrability is derived from the test. -/
theorem boundedLipschitzDistance_translation_lower_of_increment
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
    (f : BoundedLipschitzTest) (q : Spatial.EuclideanSpace3)
    (S : Set Spatial.EuclideanSpace3) (hS : MeasurableSet S) (c : ℝ)
    (hinc : ∀ x, 0 ≤ f (x+q)-f x)
    (hlower : ∀ x ∈ S, c ≤ f (x+q)-f x) :
    c*ν.real S ≤ boundedLipschitzDistance ν (translatedProbabilityMeasure q ν) := by
  have hiq : Integrable (fun x => f (x+q)) ν := (f.translate q).integrable_finite ν
  have hi := f.integrable_finite ν
  have hm : (∫ x, f x ∂translatedProbabilityMeasure q ν) = ∫ x, f (x+q) ∂ν := by
    change (∫ x, f x ∂Measure.map (fun x => x+q) ν)=_
    exact integral_map (continuous_id.add continuous_const).measurable.aemeasurable
      f.lipschitz.continuous.aestronglyMeasurable
  have he : (∫ x, f (x+q)-f x ∂ν)=
      (∫ x, f x ∂translatedProbabilityMeasure q ν)-(∫ x, f x ∂ν) := by
    rw [integral_sub hiq hi,hm]
  have hmono : (∫ x, S.indicator (fun _ => c) x ∂ν) ≤ ∫ x, f (x+q)-f x ∂ν := by
    apply integral_mono_ae ((integrable_const c).indicator hS) (hiq.sub hi)
    filter_upwards [] with x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact hlower x hx
    · rw [indicator_of_notMem hx]
      exact hinc x
  rw [integral_indicator_const c hS,smul_eq_mul] at hmono
  calc
    c*ν.real S = ν.real S*c := mul_comm _ _
    _ ≤ ∫ x, f (x+q)-f x ∂ν := hmono
    _ ≤ |∫ x, f (x+q)-f x ∂ν| := le_abs_self _
    _ = |(∫ x, f x ∂ν)-(∫ x, f x ∂translatedProbabilityMeasure q ν)| := by rw [he,abs_sub_comm]
    _ ≤ _ := boundedLipschitzDistance_test_le_finite ν (translatedProbabilityMeasure q ν) f

end Spatial.Analysis
