import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfWeak

/-! The complete positive half-space translation mode of the blueprint. -/
noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

/-- The literal translation mode p = −∂ₙQ is odd, positive and smooth,
belongs to the actual H¹₀ half-space graph, and satisfies the reflected
L₊ equation against every compact smooth test in the open half-space. -/
theorem positiveHalfSpaceMode_spec
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    (∀ x : Spatial.EuclideanSpace3,
      positiveHalfSpaceModeRepresentative n (normalReflection n x) =
        -positiveHalfSpaceModeRepresentative n x) ∧
    (∀ x ∈ positiveNormalHalfSpace n,
      0 < (positiveHalfSpaceModeRepresentative n x).re ∧
        positiveHalfSpaceModeRepresentative n x ≠ 0) ∧
    ContDiff ℝ ∞ (positiveHalfSpaceModeRepresentative n) ∧
    halfSpaceSobolevRestriction n (positiveHalfSpaceModeSobolev n) ∈
      halfSpaceZeroBoundaryGraph n ∧
    (∀ φ : HalfSpaceCompactTest n,
      ⟪sobolevEllipticTestOperator 1 (compactTestToSobolev 2 φ.val),
        (positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1)⟫_ℂ =
        ∫ x in positiveNormalHalfSpace n, star (φ.val.val x) *
          (pekarUnitChoquardPotential x * positiveHalfSpaceModeRepresentative n x +
            ((∫ y in positiveNormalHalfSpace n,
              positiveHalfSpaceModeKernel n x y *
                (positiveHalfSpaceModeRepresentative n y).re : ℝ) : ℂ))) := by
  refine ⟨positiveHalfSpaceModeRepresentative_odd n hn, ?_,
    positiveHalfSpaceModeRepresentative_contDiff n,
    positiveHalfSpaceModeSobolev_mem_zeroBoundary n hn,
    positiveHalfSpaceMode_halfSpace_weak_equation n hn⟩
  intro x hx
  have hp := positiveHalfSpaceModeRepresentative_pos n hx
  exact ⟨hp, fun h => by have := congrArg Complex.re h; simp at this; linarith⟩

end Spatial.Analysis
