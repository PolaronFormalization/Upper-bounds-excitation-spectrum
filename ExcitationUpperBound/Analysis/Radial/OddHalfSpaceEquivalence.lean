import ExcitationUpperBound.Analysis.Radial.OddSobolevRestrictionIsometry
import ExcitationUpperBound.Analysis.CompactHalfSpaceOddExtension
import ExcitationUpperBound.Analysis.HalfSpaceCoreClosure

/-! Surjectivity of actual odd restriction follows from its closed range and
the actual compact odd extensions, rather than an assumed trace theorem. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

private lemma compactHalfSpaceOddExtension_mem_odd (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) :
    compactTestToSobolev 1 (compactHalfSpaceOddExtension n φ) ∈ oddSobolevGraph n := by
  rw [mem_oddSobolevGraph_iff, sobolevOrthogonalIsometry_compactTest]
  apply sobolevWeakSpace_zeroth_injective 1
  change CompactSchwartzTest.toLp 2 (sobolevTestDerivative (SobolevMultiIndex.zero 1)
    (CompactSchwartzTest.compOrthogonal (compactHalfSpaceOddExtension n φ) (normalReflection n))) =
    -CompactSchwartzTest.toLp 2 (sobolevTestDerivative (SobolevMultiIndex.zero 1)
      (compactHalfSpaceOddExtension n φ))
  rw [sobolevTestDerivative_zero, sobolevTestDerivative_zero]
  apply Lp.ext
  filter_upwards [CompactSchwartzTest.toLp_ae 2
    (CompactSchwartzTest.compOrthogonal (compactHalfSpaceOddExtension n φ) (normalReflection n)),
    CompactSchwartzTest.toLp_ae 2 (compactHalfSpaceOddExtension n φ),
    Lp.coeFn_neg (CompactSchwartzTest.toLp 2 (compactHalfSpaceOddExtension n φ))] with x hc hp hm
  exact hc.trans ((compactHalfSpaceOddExtension_odd n φ x).trans
    ((congrArg Neg.neg hp).symm.trans hm.symm))

/-- The closed isometric range equals the source's actual compact-core closure. -/
theorem range_scaledOddSobolevRestriction_eq (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    (scaledOddSobolevRestriction n hn).toLinearMap.range = halfSpaceZeroBoundaryGraph n := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    exact scaledOddSobolevRestriction_mem_zeroBoundaryGraph n hn g
  · have hc : halfSpaceCompactCore n ≤ (scaledOddSobolevRestriction n hn).toLinearMap.range := by
      apply Submodule.span_le.mpr
      rintro _ ⟨φ, rfl⟩
      let g : ↥(oddSobolevGraph n) :=
        ⟨compactTestToSobolev 1 (compactHalfSpaceOddExtension n φ),
          compactHalfSpaceOddExtension_mem_odd n φ⟩
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      refine ⟨(Real.sqrt 2)⁻¹ • g, ?_⟩
      change (Real.sqrt 2 : ℝ) • halfSpaceSobolevRestriction n
        ((Real.sqrt 2)⁻¹ • g.val) = _
      rw [(halfSpaceSobolevRestriction n).map_smul_of_tower, smul_smul, mul_inv_cancel₀ hs, one_smul]
      exact halfSpaceSobolevRestriction_compactHalfSpaceOddExtension n hn φ
    exact (halfSpaceCompactCore n).topologicalClosure_minimal hc
      (scaledOddSobolevRestriction n hn).isometry.isClosedEmbedding.isClosed_range

/-- Every element of the defined zero-boundary space has an actual odd extension. -/
theorem oddSobolevRestriction_surjective (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    Function.Surjective (oddSobolevRestriction n hn) := by
  intro v
  have hv : v.val ∈ (scaledOddSobolevRestriction n hn).toLinearMap.range := by
    rw [range_scaledOddSobolevRestriction_eq n hn]
    exact v.property
  obtain ⟨g, hg⟩ := hv
  refine ⟨(Real.sqrt 2 : ℝ) • g, ?_⟩
  apply Subtype.ext
  change halfSpaceSobolevRestriction n ((Real.sqrt 2 : ℝ) • g.val) = v.val
  rw [(halfSpaceSobolevRestriction n).map_smul_of_tower]
  exact hg

/-- The inverse of actual restriction is the unique odd extension. -/
def oddHalfSpaceLinearEquiv (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    ↥(oddSobolevGraph n) ≃ₗ[ℂ] HalfSpaceZeroBoundarySpace n :=
  LinearEquiv.ofBijective (oddSobolevRestriction n hn).toLinearMap
    ⟨oddSobolevRestriction_injective n hn, oddSobolevRestriction_surjective n hn⟩

end Spatial.Analysis
