import ExcitationUpperBound.Pekar.ConstantPhase
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-! The pointwise kinetic decomposition and constant-quotient calculus
used in the actual Pekar phase argument. -/
noncomputable section
open scoped InnerProductSpace

namespace DifferentiableAt
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma inner_fderiv_eq_zero_of_norm_one {z : E → F} {x : E}
    (hz : DifferentiableAt ℝ z x) (hn : ∀ y, ‖z y‖ = 1) (a : E) :
    ⟪z x, fderiv ℝ z x a⟫_ℝ = 0 := by
  have he : (fun y => ‖z y‖ ^ 2) = (fun _ : E => (1 : ℝ)) := by
    funext y
    rw [hn y]
    norm_num
  have hc : HasFDerivAt (fun y => ‖z y‖ ^ 2) (0 : E →L[ℝ] ℝ) x := by
    rw [he]
    exact hasFDerivAt_const (1 : ℝ) x
  have hd := hz.hasFDerivAt.norm_sq
  have hv := congrArg (fun L : E →L[ℝ] ℝ => L a) (hd.unique hc)
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, zero_apply] at hv
  simp only [two_smul] at hv
  linarith

/-- The mixed kinetic term vanishes for a unit-norm factor, using real
inner products even when the value space is complex. -/
lemma norm_fderiv_smul_sq_of_norm_one {r : E → ℝ} {z : E → F} {x : E}
    (hr : DifferentiableAt ℝ r x) (hz : DifferentiableAt ℝ z x)
    (hn : ∀ y, ‖z y‖ = 1) (a : E) :
    ‖fderiv ℝ (fun y => r y • z y) x a‖ ^ 2 =
      (fderiv ℝ r x a) ^ 2 + (r x) ^ 2 * ‖fderiv ℝ z x a‖ ^ 2 := by
  rw [fderiv_fun_smul hr hz]
  change ‖r x • fderiv ℝ z x a + (fderiv ℝ r x a) • z x‖ ^ 2 = _
  have horth : ⟪fderiv ℝ z x a, z x⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hz.inner_fderiv_eq_zero_of_norm_one hn a
  rw [norm_add_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, horth]
  simp only [mul_zero, add_zero, hn x, mul_one, mul_pow, Real.norm_eq_abs, sq_abs]
  ring
end DifferentiableAt

namespace Spatial.Analysis

/-- Vanishing along the actual three coordinate axes makes a differentiable
quotient constant throughout the original Euclidean space. -/
lemma constant_of_coordinate_fderiv_eq_zero (z : Spatial.EuclideanSpace3 → ℂ)
    (hz : Differentiable ℝ z)
    (hzero : ∀ (x : Spatial.EuclideanSpace3) (j : Fin 3),
      fderiv ℝ z x (momentumAxis j) = 0) : ∀ x, z x = z 0 := by
  have hd (x : Spatial.EuclideanSpace3) : fderiv ℝ z x = 0 := by
    apply ContinuousLinearMap.ext
    intro a
    have he : a = ∑ j : Fin 3, (a j) • momentumAxis j := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, momentumAxis]
        using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr a).symm
    rw [he, map_sum]
    simp only [map_smul, hzero, smul_zero, Finset.sum_const_zero, ContinuousLinearMap.zero_apply]
  intro x
  exact is_const_of_fderiv_eq_zero hz hd x 0

end Spatial.Analysis
