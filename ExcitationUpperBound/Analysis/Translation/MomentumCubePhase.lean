import StrongCoupling.Spatial.Analysis.Fourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The literal phase estimate used in the weighted momentum-cube approximation.
No projection or rank assertion is assumed here. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma momentumCube_physicalPhase_sub_one (k x : Spatial.EuclideanSpace3) :
    ‖physicalPhase k x - 1‖ ≤ ‖k‖ * ‖x‖ := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -⟪x, k⟫_ℝ)
  have he : ‖physicalPhase k x - 1‖ ≤ |⟪x, k⟫_ℝ| := by
    simpa only [physicalPhase, mul_comm Complex.I, Real.norm_eq_abs, abs_neg] using h
  exact he.trans (by
    simpa only [Real.norm_eq_abs, mul_comm] using (norm_inner_le_norm (𝕜 := ℝ) x k))

/-- Replacing a momentum by its cell center costs its distance times the
spatial displacement, with the exact physical Fourier phase. -/
theorem momentumCube_physicalPhase_difference
    (k center x y : Spatial.EuclideanSpace3) :
    ‖physicalPhase k (x - y) - physicalPhase center (x - y)‖ ≤
      ‖k - center‖ * ‖x - y‖ := by
  have he : physicalPhase k (x - y) =
      physicalPhase (k - center) (x - y) * physicalPhase center (x - y) := by
    rw [← physicalPhase_add, sub_add_cancel]
  rw [he]
  have hf : physicalPhase (k - center) (x - y) * physicalPhase center (x - y) -
      physicalPhase center (x - y) =
      (physicalPhase (k - center) (x - y) - 1) * physicalPhase center (x - y) := by ring
  rw [hf, norm_mul, physicalPhase_norm, mul_one]
  exact momentumCube_physicalPhase_sub_one (k - center) (x - y)

/-- This is the source's per-cell phase estimate once the literal cube
geometry supplies its radius bound. -/
theorem momentumCube_physicalPhase_difference_of_radius
    (k center x y : Spatial.EuclideanSpace3) (h : ℝ)
    (hk : ‖k - center‖ ≤ Real.sqrt 3 * h) :
    ‖physicalPhase k (x - y) - physicalPhase center (x - y)‖ ≤
      Real.sqrt 3 * h * ‖x - y‖ :=
  (momentumCube_physicalPhase_difference k center x y).trans
    (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

end Spatial.Analysis
