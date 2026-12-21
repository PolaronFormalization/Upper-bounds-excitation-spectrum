import ExcitationUpperBound.Analysis.FiniteMeasureTranslationDistance
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

def finiteMeasureTranslationDisplacement (ν : Measure Spatial.EuclideanSpace3)
    (q : Spatial.EuclideanSpace3) : ℝ :=
  boundedLipschitzDistance ν (translatedProbabilityMeasure q ν)

theorem finiteMeasureTranslationDisplacement_nonneg (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (q : Spatial.EuclideanSpace3) :
    0 ≤ finiteMeasureTranslationDisplacement ν q := boundedLipschitzDistance_nonneg_finite _ _

theorem finiteMeasureTranslationDisplacement_zero (ν : Measure Spatial.EuclideanSpace3) :
    finiteMeasureTranslationDisplacement ν 0=0 := by
  rw [finiteMeasureTranslationDisplacement,translatedProbabilityMeasure_zero,boundedLipschitzDistance_self]

theorem finiteMeasureTranslationDisplacement_increment (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (q r : Spatial.EuclideanSpace3) :
    |finiteMeasureTranslationDisplacement ν q-finiteMeasureTranslationDisplacement ν r| ≤
      ν.real univ*dist q r := by
  have h := boundedLipschitzDistance_reverse_triangle_finite
    (translatedProbabilityMeasure q ν) (translatedProbabilityMeasure r ν) ν
  rw [boundedLipschitzDistance_symm (translatedProbabilityMeasure q ν) ν,
    boundedLipschitzDistance_symm (translatedProbabilityMeasure r ν) ν] at h
  exact h.trans (boundedLipschitzDistance_translates_bound ν q r)

theorem finiteMeasureTranslationDisplacement_lipschitz (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] :
    LipschitzWith ⟨ν.real univ,(show 0 ≤ (ν univ).toReal from ENNReal.toReal_nonneg)⟩
      (finiteMeasureTranslationDisplacement ν) := by
  apply LipschitzWith.of_dist_le_mul
  intro q r
  change |finiteMeasureTranslationDisplacement ν q-finiteMeasureTranslationDisplacement ν r| ≤
    ν.real univ*dist q r
  exact finiteMeasureTranslationDisplacement_increment ν q r

theorem finiteMeasureTranslationDisplacement_continuous (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] : Continuous (finiteMeasureTranslationDisplacement ν) :=
  (finiteMeasureTranslationDisplacement_lipschitz ν).continuous

theorem finiteMeasureTranslationDisplacement_bound (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (q : Spatial.EuclideanSpace3) :
    finiteMeasureTranslationDisplacement ν q ≤ ν.real univ*‖q‖ := by
  have h := finiteMeasureTranslationDisplacement_increment ν q 0
  rw [finiteMeasureTranslationDisplacement_zero,sub_zero,
    abs_of_nonneg (finiteMeasureTranslationDisplacement_nonneg ν q),dist_zero_right] at h
  exact h

end Spatial.Analysis
