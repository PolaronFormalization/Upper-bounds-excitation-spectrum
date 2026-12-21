import ExcitationUpperBound.Analysis.Radial.OddSobolevRestriction
import ExcitationUpperBound.Analysis.Radial.OddSobolevNorm

/-! The actual odd restriction, normalized by sqrt(2), is a complex-linear
isometry into the original restricted four-coordinate ambient. Its range lies
in the proved zero-boundary closure; surjectivity is a separate assertion. -/
noncomputable section
namespace Spatial.Analysis

/-- Scaled restriction on the original closed odd H¹ subspace. -/
def scaledOddSobolevRestriction (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    ↥(oddSobolevGraph n) →ₗᵢ[ℂ] HalfSpaceSobolevAmbient n where
  toLinearMap := ((Real.sqrt 2 : ℝ) •
    ((halfSpaceSobolevRestriction n).comp (oddSobolevGraph n).subtypeL)).toLinearMap
  norm_map' g := by
    change ‖(Real.sqrt 2 : ℝ) • halfSpaceSobolevRestriction n g.val‖ = ‖g‖
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    have hs := oddSobolev_norm_sq n hn g.val ((mem_oddSobolevGraph_iff n g.val).mp g.property)
    have hsqrt : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg g)).mp
    rw [mul_pow, hsqrt]
    exact hs.symm

@[simp] lemma scaledOddSobolevRestriction_apply (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (g : ↥(oddSobolevGraph n)) :
    scaledOddSobolevRestriction n hn g = (Real.sqrt 2 : ℝ) • halfSpaceSobolevRestriction n g.val := rfl

/-- Ordinary restriction is already injective on the actual odd subspace. -/
theorem halfSpaceSobolevRestriction_injective_on_odd (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    Function.Injective (fun g : ↥(oddSobolevGraph n) => halfSpaceSobolevRestriction n g.val) := by
  intro g h he
  apply (scaledOddSobolevRestriction n hn).injective
  change (Real.sqrt 2 : ℝ) • halfSpaceSobolevRestriction n g.val =
    (Real.sqrt 2 : ℝ) • halfSpaceSobolevRestriction n h.val
  change halfSpaceSobolevRestriction n g.val = halfSpaceSobolevRestriction n h.val at he
  rw [he]

/-- The actual closure-valued restriction is injective as well. -/
theorem oddSobolevRestriction_injective (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    Function.Injective (oddSobolevRestriction n hn) := by
  intro g h he
  apply halfSpaceSobolevRestriction_injective_on_odd n hn
  exact congrArg (fun z : HalfSpaceZeroBoundarySpace n => z.val) he

lemma scaledOddSobolevRestriction_mem_zeroBoundaryGraph (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (g : ↥(oddSobolevGraph n)) :
    scaledOddSobolevRestriction n hn g ∈ halfSpaceZeroBoundaryGraph n := by
  rw [scaledOddSobolevRestriction_apply]
  exact ((halfSpaceZeroBoundaryGraph n).restrictScalars ℝ).smul_mem _
    (odd_sobolev_restriction_mem_zeroBoundaryGraph n hn g.val
      ((mem_oddSobolevGraph_iff n g.val).mp g.property))

/-- Concrete range containment, without a surjectivity premise. -/
theorem range_scaledOddSobolevRestriction_subset (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    Set.range (scaledOddSobolevRestriction n hn) ⊆ halfSpaceZeroBoundaryGraph n := by
  rintro _ ⟨g, rfl⟩
  exact scaledOddSobolevRestriction_mem_zeroBoundaryGraph n hn g

end Spatial.Analysis
