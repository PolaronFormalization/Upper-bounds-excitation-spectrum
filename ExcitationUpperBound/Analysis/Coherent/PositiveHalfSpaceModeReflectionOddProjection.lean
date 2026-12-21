import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeReflectionOddForward

/-! The checked coordinatewise real projection preserves the actual H¹₀
closure because it sends every represented interior compact core element
to another represented interior compact core element. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_realProjection_mem_zeroBoundary
    (n : Spatial.EuclideanSpace3)
    (v : HalfSpaceZeroBoundarySpace n) :
    halfSpaceRealProjection n v.val ∈ halfSpaceZeroBoundaryGraph n := by
  obtain ⟨φ, hφ⟩ := exists_halfSpaceCore_approximation n v
  have ht := ((halfSpaceRealProjection n).continuous.tendsto v.val).comp hφ
  apply (halfSpaceCompactCore n).isClosed_topologicalClosure.mem_of_tendsto ht
  apply Eventually.of_forall
  intro k
  change halfSpaceRealProjection n
    (halfSpaceSobolevRestriction n (compactTestToSobolev 1 (φ k).val)) ∈
      halfSpaceZeroBoundaryGraph n
  rw [halfSpaceRealProjection_compactCore n (φ k)]
  exact halfSpaceCompactTest_mem_zeroBoundaryGraph n
    (positiveHalfSpaceRealCompactTest n (φ k))

end Spatial.Analysis
