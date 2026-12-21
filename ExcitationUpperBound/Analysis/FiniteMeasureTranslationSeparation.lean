import ExcitationUpperBound.Analysis.Translation.TranslationDirectionProjection
import ExcitationUpperBound.Analysis.FiniteMeasureTranslationLower
import ExcitationUpperBound.Analysis.FiniteMeasureTranslationDisplacement
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

theorem finiteMeasure_positive_closedBall (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (hν : ν ≠ 0) :
    ∃ R : ℝ, 1 ≤ R ∧ 0 < ν.real (Metric.closedBall (0 : Spatial.EuclideanSpace3) R) := by
  obtain ⟨n,hn⟩ := exists_pos_ball (0 : Spatial.EuclideanSpace3) hν
  let R : ℝ := (n:ℝ)+1
  have hR : 1 ≤ R := by
    dsimp only [R]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hsubset : Metric.ball (0 : Spatial.EuclideanSpace3) (n:ℝ) ⊆ Metric.closedBall 0 R :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by dsimp only [R]; linarith))
  have hm : 0 < ν (Metric.closedBall (0 : Spatial.EuclideanSpace3) R) := hn.trans_le (measure_mono hsubset)
  refine ⟨R,hR,?_⟩
  exact ENNReal.toReal_pos hm.ne' (measure_ne_top ν _)

/-- Every finite nonzero positive measure has a uniformly separated translation
orbit, with the SAME amplitude-plus-slope test budget as the manuscript. The
clipped projection proof also covers singular measures. -/
theorem finiteMeasureTranslationDisplacement_separated (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (hν : ν ≠ 0) (s : ℝ) (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : Spatial.EuclideanSpace3, s ≤ ‖q‖ →
      c ≤ finiteMeasureTranslationDisplacement ν q := by
  obtain ⟨R,hR,hm⟩ := finiteMeasure_positive_closedBall ν hν
  have hRpos : 0 < R := by linarith
  let a : ℝ := (1/2)*min (s/(2*R)) (1/2)
  have ha : 0 < a := by dsimp only [a]; positivity
  refine ⟨a*ν.real (Metric.closedBall (0 : Spatial.EuclideanSpace3) R),mul_pos ha hm,?_⟩
  intro q hqnorm
  have hq : q ≠ 0 := by intro h; rw [h,norm_zero] at hqnorm; linarith
  let v := translationUnitDirection q
  have hv : ‖v‖ ≤ 1 := (translationUnitDirection_norm q hq).le
  let f := clippedProjectionTest R hR v hv
  apply boundedLipschitzDistance_translation_lower_of_increment ν f q
    (Metric.closedBall 0 R) measurableSet_closedBall a
  · intro x
    exact clippedProjectionValue_direction_nonneg R hRpos q hq x
  · intro x hx
    exact clippedProjectionValue_direction_lower R hRpos s q hq hqnorm x hx

theorem finiteMeasureTranslationDisplacement_pos (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (hν : ν ≠ 0) (q : Spatial.EuclideanSpace3) (hq : q ≠ 0) :
    0 < finiteMeasureTranslationDisplacement ν q := by
  obtain ⟨c,hc,hsep⟩ := finiteMeasureTranslationDisplacement_separated ν hν ‖q‖ (norm_pos_iff.mpr hq)
  exact hc.trans_le (hsep q le_rfl)

theorem finiteMeasure_no_translation_period (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (hν : ν ≠ 0) (q : Spatial.EuclideanSpace3)
    (hperiod : translatedProbabilityMeasure q ν=ν) : q=0 := by
  by_contra hq
  have hp := finiteMeasureTranslationDisplacement_pos ν hν q hq
  unfold finiteMeasureTranslationDisplacement at hp
  rw [hperiod,boundedLipschitzDistance_self] at hp
  exact (lt_irrefl (0:ℝ)) hp

end Spatial.Analysis
