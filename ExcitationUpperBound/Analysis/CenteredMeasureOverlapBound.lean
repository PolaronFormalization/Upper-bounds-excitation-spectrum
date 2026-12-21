import ExcitationUpperBound.Pekar.Field.FieldSquareReference
noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

theorem centeredMeasure_overlap_perturbation_constants :
    ∃ D L : ℝ, 0 < D ∧ 0 ≤ L ∧
      ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] (q : Spatial.EuclideanSpace3),
        |(∫ y, pekarFieldSquareValue y ∂translatedProbabilityMeasure q ν)-
          (∫ y, (pekarFieldConvolutionRepresentative y)^4 ∂volume)| ≤
        D*boundedLipschitzDistance ν (fieldDensityMeasure pekarChosenField)+L*ν.real Set.univ*‖q‖ := by
  obtain ⟨A,L,hA,hL⟩ := pekarFieldSquareValue_bounded_lipschitz
  refine ⟨(A:ℝ)+(L:ℝ)+1,(L:ℝ),by positivity,L.coe_nonneg,?_⟩
  intro ν hν q
  letI := hν
  have hmap : Measurable (fun y : Spatial.EuclideanSpace3 => y+q) :=
    (continuous_id.add continuous_const).measurable
  have htranslate : (∫ y, pekarFieldSquareValue y ∂translatedProbabilityMeasure q ν) =
      ∫ y, pekarFieldSquareValue (y-(-q)) ∂ν := by
    change (∫ y, pekarFieldSquareValue y ∂Measure.map (fun y => y+q) ν) = _
    rw [integral_map hmap.aemeasurable hL.continuous.aestronglyMeasurable]
    simp only [sub_neg_eq_add]
  have hshift := integral_bounded_lipschitz_parameter_shift pekarFieldSquareValue A L hA hL ν (-q) 0
  rw [← htranslate] at hshift
  simp only [sub_zero,dist_zero_right,norm_neg] at hshift
  have htest := boundedLipschitzDistance_bounded_lipschitz_test pekarFieldSquareValue A L hA hL
    ν (fieldDensityMeasure pekarChosenField)
  calc
    _ = |(∫ y, pekarFieldSquareValue y ∂translatedProbabilityMeasure q ν)-
        (∫ y, pekarFieldSquareValue y ∂fieldDensityMeasure pekarChosenField)| := by
      rw [integral_pekarFieldSquareValue_reference]
    _ ≤ |(∫ y, pekarFieldSquareValue y ∂translatedProbabilityMeasure q ν)-(∫ y, pekarFieldSquareValue y ∂ν)|+
        |(∫ y, pekarFieldSquareValue y ∂ν)-(∫ y, pekarFieldSquareValue y ∂fieldDensityMeasure pekarChosenField)| :=
      abs_sub_le _ _ _
    _ ≤ (L:ℝ)*ν.real Set.univ*‖q‖+((A:ℝ)+(L:ℝ)+1)*boundedLipschitzDistance ν (fieldDensityMeasure pekarChosenField) :=
      add_le_add hshift htest
    _ = _ := by ring

end Spatial.Analysis
