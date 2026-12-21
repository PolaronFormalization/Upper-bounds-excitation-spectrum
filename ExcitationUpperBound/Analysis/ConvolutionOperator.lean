import ExcitationUpperBound.Analysis.ConvolutionRepresentation

/-! The bounded linear operator associated with the existing actual Lᵖ
translation integral. This introduces no alternative convolution carrier. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis

def translationConvolutionLinearMap (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (k : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3)) :
    Lp ℂ p (volume : Measure Spatial.EuclideanSpace3) →ₗ[ℂ]
      Lp ℂ p (volume : Measure Spatial.EuclideanSpace3) where
  toFun := translationConvolution p k
  map_add' u v := by
    unfold translationConvolution
    simp_rw [map_add, smul_add]
    exact integral_add (integrable_translationConvolution p hp k u)
      (integrable_translationConvolution p hp k v)
  map_smul' c u := by
    change translationConvolution p k (c • u) = c • translationConvolution p k u
    unfold translationConvolution
    simp_rw [map_smul, smul_comm (k _) c]
    exact integral_smul c _

/-- Actual convolution by an L¹ kernel, as a bounded linear map on the original Lᵖ. -/
def translationConvolutionCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (k : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3)) :
    Lp ℂ p (volume : Measure Spatial.EuclideanSpace3) →L[ℂ]
      Lp ℂ p (volume : Measure Spatial.EuclideanSpace3) :=
  (translationConvolutionLinearMap p hp k).mkContinuous ‖k‖
    (norm_translationConvolution_le p k)

@[simp] lemma translationConvolutionCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (k : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3))
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) :
    translationConvolutionCLM p hp k u = translationConvolution p k u := rfl

lemma norm_translationConvolutionCLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (k : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖translationConvolutionCLM p hp k‖ ≤ ‖k‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  exact norm_translationConvolution_le p k

end Spatial.Analysis
