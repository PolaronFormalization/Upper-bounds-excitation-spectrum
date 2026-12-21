import ExcitationUpperBound.Analysis.HalfSpaceCoreClosure
import Mathlib.Topology.Sequences

/-! Actual sequential compact-core approximation in the original restricted
four-coordinate definition of H¹₀. -/
noncomputable section
open Filter Set
open scoped Topology
namespace Spatial.Analysis

def halfSpaceCompactTestToZeroBoundary (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) : HalfSpaceZeroBoundarySpace n :=
  ⟨halfSpaceSobolevRestriction n (compactTestToSobolev 1 φ.val),
    halfSpaceCompactTest_mem_zeroBoundaryGraph n φ⟩

/-- Every actual zero-boundary graph element is the strong limit of a single
sequence of genuine interior compact tests. -/
theorem exists_halfSpaceCore_approximation (n : Spatial.EuclideanSpace3)
    (v : HalfSpaceZeroBoundarySpace n) :
    ∃ φ : ℕ → HalfSpaceCompactTest n,
      Tendsto (fun k => halfSpaceSobolevRestriction n
        (compactTestToSobolev 1 (φ k).val)) atTop (𝓝 v.val) := by
  have hv := v.property
  change v.val ∈ (halfSpaceZeroBoundaryGraph n : Set (HalfSpaceSobolevAmbient n)) at hv
  rw [halfSpaceZeroBoundaryGraph_eq_closure_compactCore] at hv
  obtain ⟨w, hw, ht⟩ := mem_closure_iff_seq_limit.mp hv
  choose φ hφ using hw
  refine ⟨φ, ?_⟩
  simpa only [hφ] using ht

theorem exists_halfSpaceCore_approximation_subtype (n : Spatial.EuclideanSpace3)
    (v : HalfSpaceZeroBoundarySpace n) :
    ∃ φ : ℕ → HalfSpaceCompactTest n,
      Tendsto (fun k => halfSpaceCompactTestToZeroBoundary n (φ k)) atTop (𝓝 v) := by
  obtain ⟨φ, ht⟩ := exists_halfSpaceCore_approximation n v
  exact ⟨φ, tendsto_subtype_rng.mpr ht⟩

theorem denseRange_halfSpaceCompactTestToZeroBoundary (n : Spatial.EuclideanSpace3) :
    DenseRange (halfSpaceCompactTestToZeroBoundary n) := by
  intro v
  obtain ⟨φ, ht⟩ := exists_halfSpaceCore_approximation_subtype n v
  exact mem_closure_of_tendsto ht (Eventually.of_forall (fun k => Set.mem_range_self (φ k)))

end Spatial.Analysis
