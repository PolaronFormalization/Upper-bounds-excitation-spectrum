import ExcitationUpperBound.Analysis.Radial.OddHalfSpaceEquivalence
import ExcitationUpperBound.Analysis.Radial.OddSobolevPositivePart

/-! Literal zero extension of every element of the actual H¹₀ half-space
closure. Every original weak coordinate has the genuine masked restricted
representative; the underlying full-space object is the original H¹ graph. -/
noncomputable section
open MeasureTheory Set Filter
namespace Spatial.Analysis

/-- Actual zero extension, with all four coordinate representatives and exact
restriction back to the given zero-boundary graph element. -/
theorem exists_halfSpaceZeroExtension
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (v : HalfSpaceZeroBoundarySpace n) :
    ∃ u : SobolevWeakSpace 1,
      (∀ β : SobolevMultiIndex 1, u.val β =ᵐ[volume]
        (positiveNormalHalfSpace n).indicator (v.val β)) ∧
      halfSpaceSobolevRestriction n u = v.val := by
  let a := (oddHalfSpaceLinearEquiv n hn).symm v
  let g := a.val
  have hodd : sobolevOrthogonalIsometry (normalReflection n) g = -g :=
    (mem_oddSobolevGraph_iff n g).mp a.property
  have he : halfSpaceSobolevRestriction n g = v.val := by
    have h := congrArg (fun z : HalfSpaceZeroBoundarySpace n => z.val)
      ((oddHalfSpaceLinearEquiv n hn).apply_symm_apply v)
    exact h
  have heβ (β : SobolevMultiIndex 1) :
      LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (positiveNormalHalfSpace n)
        (g.val β) = v.val β :=
    congrArg (fun z : HalfSpaceSobolevAmbient n => z β) he
  have hrep (β : SobolevMultiIndex 1) :
      ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, x ∈ positiveNormalHalfSpace n →
        g.val β x = v.val β x := by
    have hr := LpToLpRestrictCLM_coeFn ℂ (positiveNormalHalfSpace n) (g.val β)
    rw [heβ] at hr
    exact (ae_restrict_iff' (isOpen_affinePositiveHalfSpace n 0).measurableSet).mp hr.symm
  obtain ⟨u, hu⟩ := exists_oddSobolev_positiveHalfSpace n hn g hodd
  refine ⟨u, ?_, ?_⟩
  · intro β
    rw [hu β]
    filter_upwards [positiveHalfSpaceLp_ae n (g.val β), hrep β] with x hm hx
    change positiveHalfSpaceLp n (g.val β) x =
      (positiveNormalHalfSpace n).indicator (v.val β) x
    change positiveHalfSpaceLp n (g.val β) x =
      (positiveNormalHalfSpace n).indicator (g.val β) x at hm
    rw [hm]
    by_cases hmem : x ∈ positiveNormalHalfSpace n
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      exact hx hmem
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
  · apply WithLp.ofLp_injective 2
    funext β
    change LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (positiveNormalHalfSpace n)
      (u.val β) = v.val β
    rw [hu β, restrict_positiveHalfSpaceLp]
    exact heβ β

end Spatial.Analysis
