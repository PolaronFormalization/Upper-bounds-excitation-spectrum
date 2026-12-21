import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundRealCore

/-! Every fixed-real point of the existing H¹₀ graph is approximated in the
original restricted four-coordinate norm by genuine real interior tests. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

abbrev HalfSpaceRealZeroBoundarySpace (n : Spatial.EuclideanSpace3) :=
  {v : HalfSpaceZeroBoundarySpace n //
    halfSpaceRealProjection n v.val = v.val}

theorem exists_halfSpaceRealCore_approximation
    (n : Spatial.EuclideanSpace3) (v : HalfSpaceRealZeroBoundarySpace n) :
    ∃ φ : ℕ → HalfSpaceCompactTest n,
      (∀ k x, ((φ k).val.val x).im = 0) ∧
      Tendsto (fun k => halfSpaceSobolevRestriction n
        (compactTestToSobolev 1 (φ k).val)) atTop (𝓝 v.val.val) := by
  obtain ⟨ψ, hψ⟩ := exists_halfSpaceCore_approximation n v.val
  let φ : ℕ → HalfSpaceCompactTest n := fun k =>
    positiveHalfSpaceRealCompactTest n (ψ k)
  refine ⟨φ, ?_, ?_⟩
  · intro k x
    rw [show φ k = positiveHalfSpaceRealCompactTest n (ψ k) from rfl,
      positiveHalfSpaceRealCompactTest_apply]
    simp
  · have hp := ((halfSpaceRealProjection n).continuous.tendsto v.val.val).comp hψ
    have hv : halfSpaceRealProjection n v.val.val = v.val.val := v.property
    have hfun : (halfSpaceRealProjection n ∘
        fun k => halfSpaceSobolevRestriction n
          (compactTestToSobolev 1 (ψ k).val)) =
        (fun k => halfSpaceSobolevRestriction n
          (compactTestToSobolev 1 (φ k).val)) := by
      funext k
      exact halfSpaceRealProjection_compactCore n (ψ k)
    rw [hfun, hv] at hp
    exact hp

end Spatial.Analysis
