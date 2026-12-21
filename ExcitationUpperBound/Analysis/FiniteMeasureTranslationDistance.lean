import StrongCoupling.Spatial.Probability.FiniteCutoffExtraction
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace Spatial.Analysis

theorem boundedLipschitzDistance_reverse_triangle_finite
    (ν σ ρ : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] [IsFiniteMeasure ρ] :
    |boundedLipschitzDistance ν ρ-boundedLipschitzDistance σ ρ| ≤ boundedLipschitzDistance ν σ := by
  have h1 := boundedLipschitzDistance_triangle_finite ν σ ρ
  have h2 := boundedLipschitzDistance_triangle_finite σ ν ρ
  rw [boundedLipschitzDistance_symm σ ν] at h2
  exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩

theorem boundedLipschitzDistance_translate_le_finite (ν σ : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] (q : Spatial.EuclideanSpace3) :
    boundedLipschitzDistance (translatedProbabilityMeasure q ν) (translatedProbabilityMeasure q σ) ≤
      boundedLipschitzDistance ν σ := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨f,rfl⟩
  change |(∫ x, f x ∂Measure.map (fun x => x+q) ν)-
    (∫ x, f x ∂Measure.map (fun x => x+q) σ)| ≤ _
  have hq : Measurable (fun x : Spatial.EuclideanSpace3 => x+q) :=
    (continuous_id.add continuous_const).measurable
  rw [integral_map (μ := ν) hq.aemeasurable f.lipschitz.continuous.aestronglyMeasurable,
    integral_map (μ := σ) hq.aemeasurable f.lipschitz.continuous.aestronglyMeasurable]
  exact boundedLipschitzDistance_test_le_finite ν σ (f.translate q)

theorem boundedLipschitzDistance_translate_finite (ν σ : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] (q : Spatial.EuclideanSpace3) :
    boundedLipschitzDistance (translatedProbabilityMeasure q ν) (translatedProbabilityMeasure q σ)=
      boundedLipschitzDistance ν σ := by
  apply le_antisymm (boundedLipschitzDistance_translate_le_finite ν σ q)
  have h := boundedLipschitzDistance_translate_le_finite
    (translatedProbabilityMeasure q ν) (translatedProbabilityMeasure q σ) (-q)
  simpa only [translatedProbabilityMeasure_comp,neg_add_cancel,translatedProbabilityMeasure_zero] using h

theorem boundedLipschitzDistance_translates_bound (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (q r : Spatial.EuclideanSpace3) :
    boundedLipschitzDistance (translatedProbabilityMeasure q ν) (translatedProbabilityMeasure r ν) ≤
      ν.real univ*dist q r := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨f,rfl⟩
  have hq : Measurable (fun x : Spatial.EuclideanSpace3 => x+q) :=
    (continuous_id.add continuous_const).measurable
  have hr : Measurable (fun x : Spatial.EuclideanSpace3 => x+r) :=
    (continuous_id.add continuous_const).measurable
  have hiq : Integrable (fun x => f (x+q)) ν := (f.translate q).integrable_finite ν
  have hir : Integrable (fun x => f (x+r)) ν := (f.translate r).integrable_finite ν
  change |(∫ x, f x ∂Measure.map (fun x => x+q) ν)-
    (∫ x, f x ∂Measure.map (fun x => x+r) ν)| ≤ _
  rw [integral_map (μ := ν) hq.aemeasurable f.lipschitz.continuous.aestronglyMeasurable,
    integral_map (μ := ν) hr.aemeasurable f.lipschitz.continuous.aestronglyMeasurable,
    ←integral_sub hiq hir]
  have hpoint (x : Spatial.EuclideanSpace3) : ‖f (x+q)-f (x+r)‖ ≤ dist q r := by
    have hs : (f.slope:ℝ) ≤ 1 := by linarith only [f.budget,f.amplitude.coe_nonneg]
    have hh : |f (x+q)-f (x+r)| ≤ (f.slope:ℝ)*dist q r := by
      simpa only [Real.dist_eq,dist_add_left] using f.lipschitz.dist_le_mul (x+q) (x+r)
    rw [Real.norm_eq_abs]
    exact hh.trans ((mul_le_mul_of_nonneg_right hs dist_nonneg).trans_eq (one_mul _))
  simpa only [Real.norm_eq_abs,mul_comm] using
    norm_integral_le_of_norm_le_const (μ := ν) (Filter.Eventually.of_forall hpoint)

end Spatial.Analysis
