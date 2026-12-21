import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeWeakEquation

/-! The positive translation mode along a coordinate axis, with its actual
weak equation and zero-boundary half-space restriction. -/
noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

theorem positiveHalfSpaceMode_axis_data (j : Fin 3) :
    halfSpaceSobolevRestriction (momentumAxis j)
        (positiveHalfSpaceModeSobolev (momentumAxis j)) ∈
          halfSpaceZeroBoundaryGraph (momentumAxis j) ∧
      WeakLaplacianEquation 1
        ((positiveHalfSpaceModeSobolev (momentumAxis j)).val
          (SobolevMultiIndex.zero 1))
        (pekarUnitLinearizedSource
          (positiveHalfSpaceModeSobolev (momentumAxis j))) ∧
      ContDiff ℝ ∞ (positiveHalfSpaceModeRepresentative (momentumAxis j)) ∧
      (∀ x ∈ positiveNormalHalfSpace (momentumAxis j),
        0 < (positiveHalfSpaceModeRepresentative (momentumAxis j) x).re) := by
  refine ⟨positiveHalfSpaceModeSobolev_mem_zeroBoundary _ (momentumAxis_norm j),
    positiveHalfSpaceMode_axis_weak_equation j,
    positiveHalfSpaceModeRepresentative_contDiff _, ?_⟩
  intro x hx
  exact positiveHalfSpaceModeRepresentative_pos _ hx

end Spatial.Analysis
