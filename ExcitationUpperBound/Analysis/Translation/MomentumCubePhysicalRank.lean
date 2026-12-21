import ExcitationUpperBound.Analysis.Translation.MomentumCubePhysicalProjection

/-! Actual physical finite-dimensional range and orthogonal projection identity. -/
noncomputable section
namespace Spatial.Analysis

/-- The literal weighted momentum span transported into physical L². -/
def momentumCubePhysicalSpan (Λ h : ℝ) (hΛ : 0 < Λ) (y : Spatial.EuclideanSpace3) :
    Submodule ℂ Spatial.OnePhonon :=
  (momentumCubeSpan Λ h hΛ y).map
    (physicalFourierUnitary (H := ℂ)).symm.toLinearEquiv.toLinearMap

private instance momentumCubePhysicalSpan_finiteDimensional (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) : FiniteDimensional ℂ (momentumCubePhysicalSpan Λ h hΛ y) := by
  unfold momentumCubePhysicalSpan
  infer_instance

/-- The transported operator is the genuine orthogonal projection onto its
actual physical finite-dimensional span. -/
lemma momentumCubePhysicalProjection_eq_starProjection (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) :
    momentumCubePhysicalProjection Λ h hΛ y = (momentumCubePhysicalSpan Λ h hΛ y).starProjection := by
  apply ContinuousLinearMap.ext
  intro f
  exact (Submodule.starProjection_map_apply (physicalFourierUnitary (H := ℂ)).symm
    (momentumCubeSpan Λ h hΛ y) f).symm

lemma momentumCubePhysicalProjection_range (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) :
    (momentumCubePhysicalProjection Λ h hΛ y).range = momentumCubePhysicalSpan Λ h hΛ y := by
  rw [momentumCubePhysicalProjection_eq_starProjection, Submodule.range_starProjection]

/-- The physical projection has the blueprint's exact finite rank bound. -/
theorem momentumCubePhysicalProjection_rank_le (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (y : Spatial.EuclideanSpace3) :
    (Module.finrank ℂ (momentumCubePhysicalProjection Λ h hΛ y).range : ℝ) ≤
      (2 * Λ / h + 3) ^ 3 := by
  rw [momentumCubePhysicalProjection_range]
  have hr : Module.finrank ℂ (momentumCubePhysicalSpan Λ h hΛ y) ≤
      Module.finrank ℂ (momentumCubeSpan Λ h hΛ y) :=
    Submodule.finrank_map_le _ _
  calc
    _ ≤ (Module.finrank ℂ (momentumCubeSpan Λ h hΛ y) : ℝ) := by exact_mod_cast hr
    _ ≤ _ := momentumCubeSpan_finrank_le Λ h hΛ hh y

lemma momentumCubePhysicalProjection_idempotent (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (f : Spatial.OnePhonon) :
    momentumCubePhysicalProjection Λ h hΛ y (momentumCubePhysicalProjection Λ h hΛ y f) =
      momentumCubePhysicalProjection Λ h hΛ y f := by
  simp only [momentumCubePhysicalProjection_eq_starProjection]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)

end Spatial.Analysis
