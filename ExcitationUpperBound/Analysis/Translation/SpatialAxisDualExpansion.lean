import ExcitationUpperBound.Analysis.Translation.SpatialAxisOperatorNorm
noncomputable section
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis

def spatialAxisCovector (j : Fin 3) : Spatial.EuclideanSpace3 →L[ℝ] ℝ := innerSL ℝ (momentumAxis j)

theorem spatialAxisCovector_apply (j : Fin 3) (x : Spatial.EuclideanSpace3) : spatialAxisCovector j x=x j := by
  rw [spatialAxisCovector,innerSL_apply_apply,real_inner_comm,inner_momentumAxis]

theorem spatialAxis_real_clm_expansion (L : Spatial.EuclideanSpace3 →L[ℝ] ℝ) :
    L=∑ j : Fin 3, L (momentumAxis j) • spatialAxisCovector j := by
  ext x
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,spatialAxisCovector_apply,smul_eq_mul]
  have h := congrArg L (spatialAxis_expansion x)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  simpa only [mul_comm] using h.symm

end Spatial.Analysis
