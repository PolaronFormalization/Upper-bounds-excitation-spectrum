import ExcitationUpperBound.Pekar.Decay.ExponentialBarrier
import StrongCoupling.Spatial.Analysis.PhaseDerivative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Coordinate traces of the actual smooth exponential barrier. No exterior
comparison or weak testing principle is asserted in this module. -/
noncomputable section
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

/-- The ordinary coordinate trace on the fixed three-dimensional space. -/
def pekarBarrierLaplacian (f : Spatial.EuclideanSpace3 → ℝ)
    (x : Spatial.EuclideanSpace3) : ℝ :=
  ∑ j : Fin 3, fderiv ℝ (fun y => fderiv ℝ f y (momentumAxis j)) x (momentumAxis j)

private def radialFactor (v x : Spatial.EuclideanSpace3) : ℝ :=
  ⟪v, x⟫_ℝ * (pekarBarrierRadius x)⁻¹

private lemma radius_direction (v : Spatial.EuclideanSpace3) :
    (fun x => fderiv ℝ pekarBarrierRadius x v) = radialFactor v := by
  funext x
  rw [fderiv_pekarBarrierRadius_apply, real_inner_comm]
  rfl

private lemma radialFactor_hasFDerivAt (v x : Spatial.EuclideanSpace3) :
    HasFDerivAt (radialFactor v)
      (⟪v, x⟫_ℝ • ((-(pekarBarrierRadius x ^ 2)⁻¹) •
        ((1 / (2 * pekarBarrierRadius x)) • (2 • innerSL ℝ x))) +
        (pekarBarrierRadius x)⁻¹ • innerSL ℝ v) x := by
  exact (innerSL ℝ v).hasFDerivAt.mul
    ((hasDerivAt_inv (pekarBarrierRadius_pos x).ne').comp_hasFDerivAt x
      (hasFDerivAt_pekarBarrierRadius x))

private lemma radialFactor_fderiv_apply (v x : Spatial.EuclideanSpace3) :
    fderiv ℝ (radialFactor v) x v =
      ‖v‖ ^ 2 / pekarBarrierRadius x -
        ⟪x, v⟫_ℝ ^ 2 / pekarBarrierRadius x ^ 3 := by
  rw [(radialFactor_hasFDerivAt v x).fderiv]
  simp only [ContinuousLinearMap.add_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, real_inner_self_eq_norm_sq]
  rw [real_inner_comm v x]
  field_simp [(pekarBarrierRadius_pos x).ne']
  <;> ring

lemma pekarBarrierRadius_second_direction (v x : Spatial.EuclideanSpace3) :
    fderiv ℝ (fun y => fderiv ℝ pekarBarrierRadius y v) x v =
      ‖v‖ ^ 2 / pekarBarrierRadius x -
        ⟪x, v⟫_ℝ ^ 2 / pekarBarrierRadius x ^ 3 := by
  rw [radius_direction]
  exact radialFactor_fderiv_apply v x

private lemma inner_axis (x : Spatial.EuclideanSpace3) (j : Fin 3) :
    ⟪x, momentumAxis j⟫_ℝ = x j := by
  simp [momentumAxis, EuclideanSpace.inner_single_right]

lemma pekarBarrierRadius_laplacian (x : Spatial.EuclideanSpace3) :
    pekarBarrierLaplacian pekarBarrierRadius x =
      (3 + 2 * ‖x‖ ^ 2) / pekarBarrierRadius x ^ 3 := by
  unfold pekarBarrierLaplacian
  simp_rw [pekarBarrierRadius_second_direction, momentumAxis_norm, inner_axis]
  have hn : (x 0)^2 + (x 1)^2 + (x 2)^2 = ‖x‖ ^ 2 := by
    simpa only [Fin.sum_univ_three] using (EuclideanSpace.real_norm_sq_eq x).symm
  rw [Fin.sum_univ_three]
  have hs := pekarBarrierRadius_sq x
  field_simp [(pekarBarrierRadius_pos x).ne']
  nlinarith [hs, hn]

lemma pekarBarrierRadius_cube (x : Spatial.EuclideanSpace3) :
    pekarBarrierRadius x ^ 3 = (1 + ‖x‖ ^ 2) ^ ((3 : ℝ) / 2) := by
  unfold pekarBarrierRadius
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)]
  congr 1
  norm_num

lemma pekarBarrierRadius_laplacian_rpow (x : Spatial.EuclideanSpace3) :
    pekarBarrierLaplacian pekarBarrierRadius x =
      (3 + 2 * ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [pekarBarrierRadius_laplacian, pekarBarrierRadius_cube]

lemma pekarBarrierRadius_laplacian_pos (x : Spatial.EuclideanSpace3) :
    0 < pekarBarrierLaplacian pekarBarrierRadius x := by
  rw [pekarBarrierRadius_laplacian]
  exact div_pos (by positivity) (pow_pos (pekarBarrierRadius_pos x) _)

private lemma barrier_direction (A a : ℝ) (v : Spatial.EuclideanSpace3) :
    (fun x => fderiv ℝ (pekarExponentialBarrier A a) x v) =
      fun x => -a * pekarExponentialBarrier A a x * radialFactor v x := by
  funext x
  rw [fderiv_pekarExponentialBarrier_apply]
  simp only [radialFactor, div_eq_mul_inv, real_inner_comm x v]

lemma pekarExponentialBarrier_second_direction (A a : ℝ)
    (v x : Spatial.EuclideanSpace3) :
    fderiv ℝ (fun y => fderiv ℝ (pekarExponentialBarrier A a) y v) x v =
      pekarExponentialBarrier A a x *
        (a ^ 2 * (⟪x, v⟫_ℝ / pekarBarrierRadius x) ^ 2 -
          a * (‖v‖ ^ 2 / pekarBarrierRadius x -
            ⟪x, v⟫_ℝ ^ 2 / pekarBarrierRadius x ^ 3)) := by
  rw [barrier_direction]
  have hw := (pekarExponentialBarrier_contDiff A a).differentiable
    (by simp) x
  have hr := (radialFactor_hasFDerivAt v x).differentiableAt
  change (fderiv ℝ ((fun y : Spatial.EuclideanSpace3 =>
    -a * pekarExponentialBarrier A a y) * radialFactor v) x) v = _
  rw [fderiv_mul (hw.const_mul (-a)) hr]
  simp only [ContinuousLinearMap.add_apply, smul_apply, smul_eq_mul]
  rw [fderiv_const_mul hw, radialFactor_fderiv_apply]
  simp only [smul_apply, smul_eq_mul]
  rw [fderiv_pekarExponentialBarrier_apply]
  simp only [radialFactor, real_inner_comm v x, div_eq_mul_inv]
  ring

lemma pekarExponentialBarrier_laplacian (A a : ℝ) (x : Spatial.EuclideanSpace3) :
    pekarBarrierLaplacian (pekarExponentialBarrier A a) x =
      pekarExponentialBarrier A a x *
        (a ^ 2 * (‖x‖ ^ 2 / pekarBarrierRadius x ^ 2) -
          a * pekarBarrierLaplacian pekarBarrierRadius x) := by
  unfold pekarBarrierLaplacian
  simp_rw [pekarExponentialBarrier_second_direction, pekarBarrierRadius_second_direction,
    momentumAxis_norm, inner_axis]
  have hn : (x 0)^2 + (x 1)^2 + (x 2)^2 = ‖x‖ ^ 2 := by
    simpa only [Fin.sum_univ_three] using (EuclideanSpace.real_norm_sq_eq x).symm
  simp only [Fin.sum_univ_three]
  rw [← hn]
  field_simp [(pekarBarrierRadius_pos x).ne']
  <;> ring

/-- Pointwise exterior supersolution, under precisely the source's local
potential inequality. Integrability and exterior comparison are not premises. -/
theorem pekarExponentialBarrier_supersolution {A a μ : ℝ}
    (hA : 0 ≤ A) (ha : 0 < a) (U : Spatial.EuclideanSpace3 → ℝ)
    (x : Spatial.EuclideanSpace3) (hU : U x ≤ μ - a ^ 2) :
    0 ≤ -pekarBarrierLaplacian (pekarExponentialBarrier A a) x +
      (μ - U x) * pekarExponentialBarrier A a x := by
  rw [pekarExponentialBarrier_laplacian]
  have hw := pekarExponentialBarrier_nonneg hA a x
  have hratio : ‖x‖ ^ 2 / pekarBarrierRadius x ^ 2 ≤ 1 := by
    apply (div_le_one (pow_pos (pekarBarrierRadius_pos x) 2)).mpr
    rw [pekarBarrierRadius_sq]
    linarith
  have hd := mul_nonneg ha.le (pekarBarrierRadius_laplacian_pos x).le
  have hb : 0 ≤ a * pekarBarrierLaplacian pekarBarrierRadius x -
      a ^ 2 * (‖x‖ ^ 2 / pekarBarrierRadius x ^ 2) + μ - U x := by
    nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hratio)]
  nlinarith [mul_nonneg hw hb]

end Spatial.Analysis
