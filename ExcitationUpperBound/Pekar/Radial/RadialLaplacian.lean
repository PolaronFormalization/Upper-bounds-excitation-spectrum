import ExcitationUpperBound.Pekar.Radial.RadialOrigin
import ExcitationUpperBound.Pekar.Decay.ExponentialSupersolution

/-! Actual coordinate differentiation of the Euclidean radius away from zero.
These calculations prepare the radial Euler equation. -/
noncomputable section
open scoped ContDiff InnerProductSpace Topology
namespace Spatial.Analysis

lemma pekarRadialNorm_hasFDerivAt (x : Spatial.EuclideanSpace3) (hx : x ≠ 0) :
    HasFDerivAt (fun y : Spatial.EuclideanSpace3 => ‖y‖)
      ((1 / (2 * ‖x‖)) • (2 • innerSL ℝ x)) x := by
  have hd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hd

lemma pekarRadialNorm_fderiv_apply (x v : Spatial.EuclideanSpace3) (hx : x ≠ 0) :
    fderiv ℝ (fun y : Spatial.EuclideanSpace3 => ‖y‖) x v = ⟪v, x⟫_ℝ / ‖x‖ := by
  rw [(pekarRadialNorm_hasFDerivAt x hx).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm v x]
  field_simp [norm_ne_zero_iff.mpr hx]
  <;> ring

def pekarRadialNormDirection (v x : Spatial.EuclideanSpace3) : ℝ :=
  ⟪v, x⟫_ℝ * ‖x‖⁻¹

lemma pekarRadialNormDirection_hasFDerivAt (v x : Spatial.EuclideanSpace3) (hx : x ≠ 0) :
    HasFDerivAt (pekarRadialNormDirection v)
      (⟪v, x⟫_ℝ • ((-(‖x‖ ^ 2)⁻¹) •
        ((1 / (2 * ‖x‖)) • (2 • innerSL ℝ x))) +
        ‖x‖⁻¹ • innerSL ℝ v) x := by
  exact (innerSL ℝ v).hasFDerivAt.mul
    ((hasDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp_hasFDerivAt x
      (pekarRadialNorm_hasFDerivAt x hx))

lemma pekarRadialNormDirection_fderiv_apply (v x : Spatial.EuclideanSpace3) (hx : x ≠ 0) :
    fderiv ℝ (pekarRadialNormDirection v) x v =
      ‖v‖ ^ 2 / ‖x‖ - ⟪v, x⟫_ℝ ^ 2 / ‖x‖ ^ 3 := by
  rw [(pekarRadialNormDirection_hasFDerivAt v x hx).fderiv]
  simp only [ContinuousLinearMap.add_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, real_inner_self_eq_norm_sq]
  rw [real_inner_comm v x]
  field_simp [norm_ne_zero_iff.mpr hx]
  <;> ring

lemma euclidean_norm_second_direction (v x : Spatial.EuclideanSpace3) (hx : x ≠ 0) :
    fderiv ℝ (fun y => fderiv ℝ (fun z : Spatial.EuclideanSpace3 => ‖z‖) y v) x v =
      ‖v‖ ^ 2 / ‖x‖ - ⟪v, x⟫_ℝ ^ 2 / ‖x‖ ^ 3 := by
  have he : (fun y => fderiv ℝ (fun z : Spatial.EuclideanSpace3 => ‖z‖) y v) =ᶠ[𝓝 x]
      pekarRadialNormDirection v := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    change y ≠ 0 at hy
    rw [pekarRadialNorm_fderiv_apply y v hy]
    rfl
  rw [he.fderiv_eq]
  exact pekarRadialNormDirection_fderiv_apply v x hx

lemma euclidean_norm_laplacian (x : Spatial.EuclideanSpace3) (hx : x ≠ 0) :
    pekarBarrierLaplacian (fun y : Spatial.EuclideanSpace3 => ‖y‖) x = 2 / ‖x‖ := by
  unfold pekarBarrierLaplacian
  simp_rw [euclidean_norm_second_direction _ x hx, momentumAxis_norm]
  have hi (j : Fin 3) : ⟪momentumAxis j, x⟫_ℝ = x j := by
    simp [momentumAxis, EuclideanSpace.inner_single_left]
  simp_rw [hi]
  have hn : (x 0)^2 + (x 1)^2 + (x 2)^2 = ‖x‖ ^ 2 := by
    simpa only [Fin.sum_univ_three] using (EuclideanSpace.real_norm_sq_eq x).symm
  rw [Fin.sum_univ_three]
  field_simp [norm_ne_zero_iff.mpr hx]
  nlinarith [hn]

end Spatial.Analysis
