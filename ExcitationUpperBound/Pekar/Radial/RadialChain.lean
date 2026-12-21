import ExcitationUpperBound.Pekar.Radial.RadialLaplacian

/-! The radial trace formula is obtained by differentiating the actual norm
composition, not taken as a radial PDE hypothesis. -/
noncomputable section
open scoped ContDiff InnerProductSpace Topology
namespace Spatial.Analysis

lemma pekarRadialComposition_direction (Q : ℝ → ℝ) (hQ : ContDiff ℝ ∞ Q)
    (x v : Spatial.EuclideanSpace3) (hx : x ≠ 0) :
    fderiv ℝ (fun y : Spatial.EuclideanSpace3 => Q ‖y‖) x v =
      deriv Q ‖x‖ * pekarRadialNormDirection v x := by
  have hd := ((hQ.differentiable (by simp)) ‖x‖).hasDerivAt.comp_hasFDerivAt x
    (pekarRadialNorm_hasFDerivAt x hx)
  change (fderiv ℝ (Q ∘ (norm : Spatial.EuclideanSpace3 → ℝ)) x) v = _
  rw [hd.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  unfold pekarRadialNormDirection
  rw [real_inner_comm v x]
  field_simp [norm_ne_zero_iff.mpr hx]
  <;> ring

lemma pekarRadialComposition_second_direction (Q : ℝ → ℝ) (hQ : ContDiff ℝ ∞ Q)
    (x v : Spatial.EuclideanSpace3) (hx : x ≠ 0) :
    fderiv ℝ (fun y => fderiv ℝ (fun z : Spatial.EuclideanSpace3 => Q ‖z‖) y v) x v =
      deriv (deriv Q) ‖x‖ * (⟪v, x⟫_ℝ / ‖x‖) ^ 2 +
      deriv Q ‖x‖ * (‖v‖ ^ 2 / ‖x‖ - ⟪v, x⟫_ℝ ^ 2 / ‖x‖ ^ 3) := by
  have hQ' : ContDiff ℝ ∞ (deriv Q) := (contDiff_infty_iff_deriv.mp hQ).2
  have he : (fun y => fderiv ℝ (fun z : Spatial.EuclideanSpace3 => Q ‖z‖) y v) =ᶠ[𝓝 x]
      (fun y : Spatial.EuclideanSpace3 => deriv Q ‖y‖ * pekarRadialNormDirection v y) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact pekarRadialComposition_direction Q hQ y v hy
  rw [he.fderiv_eq]
  have hp := ((hQ'.differentiable (by simp)) ‖x‖).hasDerivAt.comp_hasFDerivAt x
    (pekarRadialNorm_hasFDerivAt x hx)
  change HasFDerivAt (fun y : Spatial.EuclideanSpace3 => deriv Q ‖y‖) _ x at hp
  change (fderiv ℝ ((fun y : Spatial.EuclideanSpace3 => deriv Q ‖y‖) *
    pekarRadialNormDirection v) x) v = _
  rw [fderiv_mul hp.differentiableAt
    (pekarRadialNormDirection_hasFDerivAt v x hx).differentiableAt]
  simp only [ContinuousLinearMap.add_apply, smul_apply, smul_eq_mul]
  rw [pekarRadialNormDirection_fderiv_apply v x hx,
    pekarRadialComposition_direction (deriv Q) hQ' x v hx]
  unfold pekarRadialNormDirection
  simp only [div_eq_mul_inv]
  ring

lemma pekarRadialComposition_laplacian (Q : ℝ → ℝ) (hQ : ContDiff ℝ ∞ Q)
    (x : Spatial.EuclideanSpace3) (hx : x ≠ 0) :
    pekarBarrierLaplacian (fun y : Spatial.EuclideanSpace3 => Q ‖y‖) x =
      deriv (deriv Q) ‖x‖ + 2 / ‖x‖ * deriv Q ‖x‖ := by
  unfold pekarBarrierLaplacian
  simp_rw [pekarRadialComposition_second_direction Q hQ x _ hx, momentumAxis_norm]
  have hi (j : Fin 3) : ⟪momentumAxis j, x⟫_ℝ = x j := by
    simp [momentumAxis, EuclideanSpace.inner_single_left]
  simp_rw [hi]
  have hn : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = ‖x‖ ^ 2 := by
    simpa only [Fin.sum_univ_three] using (EuclideanSpace.real_norm_sq_eq x).symm
  simp only [Fin.sum_univ_three]
  calc
    _ = deriv (deriv Q) ‖x‖ *
        (((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) / ‖x‖ ^ 2) +
        deriv Q ‖x‖ * (3 / ‖x‖ -
          ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) / ‖x‖ ^ 3) := by
      simp only [div_pow]
      ring
    _ = _ := by
      rw [hn]
      field_simp [norm_ne_zero_iff.mpr hx]
      <;> ring

end Spatial.Analysis
