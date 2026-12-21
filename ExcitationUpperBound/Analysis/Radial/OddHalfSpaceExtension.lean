import ExcitationUpperBound.Analysis.Radial.OddHalfSpaceEquivalence

/-! The restriction bijection has the exact squared norms of the source, and
a bounded inverse on the actual zero-boundary closure. -/
noncomputable section
namespace Spatial.Analysis

lemma oddHalfSpaceLinearEquiv_norm_sq (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (g : ↥(oddSobolevGraph n)) :
    ‖g‖^2 = 2 * ‖oddHalfSpaceLinearEquiv n hn g‖^2 :=
  oddSobolev_norm_sq n hn g.val ((mem_oddSobolevGraph_iff n g.val).mp g.property)

lemma oddHalfSpaceLinearEquiv_symm_norm_sq (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (v : HalfSpaceZeroBoundarySpace n) :
    ‖(oddHalfSpaceLinearEquiv n hn).symm v‖^2 = 2 * ‖v‖^2 := by
  simpa only [LinearEquiv.apply_symm_apply] using
    oddHalfSpaceLinearEquiv_norm_sq n hn ((oddHalfSpaceLinearEquiv n hn).symm v)

/-- Actual restriction and its unique odd extension are bounded in both directions. -/
def oddHalfSpaceEquiv (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    ↥(oddSobolevGraph n) ≃L[ℂ] HalfSpaceZeroBoundarySpace n :=
  (oddHalfSpaceLinearEquiv n hn).toContinuousLinearEquivOfBounds 1 2
    (fun g => by
      have h := oddHalfSpaceLinearEquiv_norm_sq n hn g
      simp only [one_mul]
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      calc
        ‖oddHalfSpaceLinearEquiv n hn g‖^2 ≤ 2 * ‖oddHalfSpaceLinearEquiv n hn g‖^2 :=
          le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
        _ = ‖g‖^2 := h.symm)
    (fun v => by
      have h := oddHalfSpaceLinearEquiv_symm_norm_sq n hn v
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg v))).mp
      calc
        ‖(oddHalfSpaceLinearEquiv n hn).symm v‖^2 = 2 * ‖v‖^2 := h
        _ ≤ 4 * ‖v‖^2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
        _ = (2 * ‖v‖)^2 := by ring)

end Spatial.Analysis
