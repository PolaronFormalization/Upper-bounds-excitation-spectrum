import ExcitationUpperBound.Analysis.CompactHalfSpaceCutoff
import ExcitationUpperBound.Analysis.Sobolev.SobolevCoordinateLimits
import ExcitationUpperBound.Analysis.HalfSpaceSobolevDomain

/-! Zero extension of the positive restriction of an actual compact odd test
belongs to the original weak H¹ graph, by genuine boundary cutoffs. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Spatial.Analysis

theorem exists_compactOdd_positivePart
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (φ : CompactSchwartzTest)
    (hodd : ∀ x, φ.val (normalReflection n x) = -φ.val x)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (ht : Tendsto ε atTop (𝓝 0)) :
    ∃ g : SobolevWeakSpace 1,
      (∀ β, g.val β = positiveHalfSpaceLp n ((compactTestToSobolev 1 φ).val β)) ∧
      Tendsto (fun k => compactTestToSobolev 1 (compactHalfSpaceCutoff n (ε k) φ))
        atTop (𝓝 g) := by
  apply exists_sobolevWeakSpace_coordinate_limit
  intro β
  obtain ⟨o, rfl⟩ := sobolevOrderOneIndexEquiv.surjective β
  cases o with
  | none =>
    change Tendsto (fun k => CompactSchwartzTest.toLp 2
      (sobolevTestDerivative (SobolevMultiIndex.zero 1) (compactHalfSpaceCutoff n (ε k) φ)))
      atTop (𝓝 (positiveHalfSpaceLp n (CompactSchwartzTest.toLp 2
        (sobolevTestDerivative (SobolevMultiIndex.zero 1) φ))))
    simp only [sobolevTestDerivative_zero, toLp_compactHalfSpaceCutoff]
    exact halfSpaceBoundaryCutoffLp_tendsto n (CompactSchwartzTest.toLp 2 φ) ε hε ht
  | some j =>
    change Tendsto (fun k => CompactSchwartzTest.toLp 2
      (sobolevTestDerivative (sobolevFirstIndex j) (compactHalfSpaceCutoff n (ε k) φ)))
      atTop (𝓝 (positiveHalfSpaceLp n (CompactSchwartzTest.toLp 2
        (sobolevTestDerivative (sobolevFirstIndex j) φ))))
    simp only [sobolevTestDerivative_firstIndex, toLp_coordinateDerivative_compactHalfSpaceCutoff]
    simpa only [add_zero] using
      (halfSpaceBoundaryCutoffLp_tendsto n
        (CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)) ε hε ht).add
        (tendsto_oddBoundaryCutoffErrorClass_zero n hn φ hodd ε hε ht j)

lemma restrict_positiveHalfSpaceLp (n : Spatial.EuclideanSpace3) (u : Spatial.OnePhonon) :
    LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (positiveNormalHalfSpace n)
      (positiveHalfSpaceLp n u) =
    LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (positiveNormalHalfSpace n) u := by
  apply Lp.ext
  have hs : MeasurableSet (positiveNormalHalfSpace n) :=
    (isOpen_lt continuous_const (innerSL ℝ n).continuous).measurableSet
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ (positiveNormalHalfSpace n) (positiveHalfSpaceLp n u),
    LpToLpRestrictCLM_coeFn ℂ (positiveNormalHalfSpace n) u,
    ae_restrict_of_ae (positiveHalfSpaceLp_ae n u), ae_restrict_mem hs] with x hl hr hp hx
  exact hl.trans (hp.trans ((Set.indicator_of_mem hx u).trans hr.symm))

theorem compactOdd_restriction_mem_zeroBoundaryGraph
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (φ : CompactSchwartzTest)
    (hodd : ∀ x, φ.val (normalReflection n x) = -φ.val x)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (ht : Tendsto ε atTop (𝓝 0)) :
    halfSpaceSobolevRestriction n (compactTestToSobolev 1 φ) ∈ halfSpaceZeroBoundaryGraph n := by
  obtain ⟨g, hg, hlim⟩ := exists_compactOdd_positivePart n hn φ hodd ε hε ht
  have he : halfSpaceSobolevRestriction n g =
      halfSpaceSobolevRestriction n (compactTestToSobolev 1 φ) := by
    apply WithLp.ofLp_injective 2
    funext β
    change LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 (positiveNormalHalfSpace n)
      (g.val β) = _
    rw [hg β, restrict_positiveHalfSpaceLp]
    rfl
  rw [← he]
  apply (halfSpaceCompactCore n).isClosed_topologicalClosure.mem_of_tendsto
    ((halfSpaceSobolevRestriction n).continuous.tendsto g |>.comp hlim)
  exact Eventually.of_forall (fun k => halfSpaceCompactTest_mem_zeroBoundaryGraph n
    ⟨compactHalfSpaceCutoff n (ε k) φ,
      tsupport_compactHalfSpaceCutoff_subset_positive n (hε k) φ⟩)

end Spatial.Analysis
