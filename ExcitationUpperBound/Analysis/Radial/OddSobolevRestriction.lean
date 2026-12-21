import ExcitationUpperBound.Analysis.CompactOddPositivePart
import ExcitationUpperBound.Analysis.Radial.OddSobolevCore

/-! Every actual odd H¹ function restricts into the genuine zero-boundary
closure; oddness is a closed linear condition on the existing graph. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Spatial.Analysis

theorem odd_sobolev_restriction_mem_zeroBoundaryGraph
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (g : SobolevWeakSpace 1)
    (hodd : sobolevOrthogonalIsometry (normalReflection n) g = -g) :
    halfSpaceSobolevRestriction n g ∈ halfSpaceZeroBoundaryGraph n := by
  obtain ⟨φ, hφ, ht⟩ := exists_odd_sobolevCore_approximation n g hodd
  apply (halfSpaceCompactCore n).isClosed_topologicalClosure.mem_of_tendsto
    ((halfSpaceSobolevRestriction n).continuous.tendsto g |>.comp ht)
  apply Eventually.of_forall
  intro k
  exact compactOdd_restriction_mem_zeroBoundaryGraph n hn (φ k) (hφ k)
    (fun j => 1 / ((j : ℝ) + 1)) (fun j => by positivity)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The actual closed subspace of odd original H¹ graph elements. -/
def oddSobolevGraph (n : Spatial.EuclideanSpace3) : Submodule ℂ (SobolevWeakSpace 1) :=
  ((sobolevOrthogonalIsometry (normalReflection n)).toLinearIsometry.toContinuousLinearMap + ContinuousLinearMap.id ℂ (SobolevWeakSpace 1)).ker

lemma mem_oddSobolevGraph_iff (n : Spatial.EuclideanSpace3) (g : SobolevWeakSpace 1) :
    g ∈ oddSobolevGraph n ↔ sobolevOrthogonalIsometry (normalReflection n) g = -g := by
  change sobolevOrthogonalIsometry (normalReflection n) g + g = 0 ↔ _
  exact eq_neg_iff_add_eq_zero.symm

instance (n : Spatial.EuclideanSpace3) : CompleteSpace ↥(oddSobolevGraph n) :=
  (((sobolevOrthogonalIsometry (normalReflection n)).toLinearIsometry.toContinuousLinearMap + ContinuousLinearMap.id ℂ (SobolevWeakSpace 1)).isClosed_ker).completeSpace_coe

/-- Restriction into the actual closure, with no trace or extension premise. -/
def oddSobolevRestriction (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    ↥(oddSobolevGraph n) →L[ℂ] HalfSpaceZeroBoundarySpace n :=
  ((halfSpaceSobolevRestriction n).comp (oddSobolevGraph n).subtypeL).codRestrict
    (halfSpaceZeroBoundaryGraph n) (fun g =>
      odd_sobolev_restriction_mem_zeroBoundaryGraph n hn g.val
        ((mem_oddSobolevGraph_iff n g.val).mp g.property))

end Spatial.Analysis
