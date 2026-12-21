import ExcitationUpperBound.Pekar.Radial.RadialChain

/-! The radial Euler ODE for the actual barycenter-centered profile. The
coordinate trace is derived from the audited all-point classical equation. -/
noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

private lemma centered_real_direction (f : Spatial.EuclideanSpace3 → ℂ)
    (hf : Differentiable ℝ f) (b x v : Spatial.EuclideanSpace3) :
    fderiv ℝ (fun y => (f (y + b)).re) x v = (fderiv ℝ f (x + b) v).re := by
  have hd := Complex.reCLM.hasFDerivAt.comp x
    ((hf (x + b)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const b))
  have hd' : HasFDerivAt (fun y : Spatial.EuclideanSpace3 => (f (y + b)).re)
      (Complex.reCLM.comp (fderiv ℝ f (x + b))) x := by
    simpa only [Function.comp_def, id_eq, Complex.reCLM_apply, ContinuousLinearMap.comp_id] using hd
  rw [hd'.fderiv]
  rfl

private lemma centered_real_second (f : Spatial.EuclideanSpace3 → ℂ)
    (hf : ContDiff ℝ ∞ f) (b x v : Spatial.EuclideanSpace3) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => (f (z + b)).re) y v) x v =
      (fderiv ℝ (fun y => fderiv ℝ f y v) (x + b) v).re := by
  have he : (fun y => fderiv ℝ (fun z => (f (z + b)).re) y v) =
      fun y => (fderiv ℝ f (y + b) v).re := by
    funext y
    exact centered_real_direction f (hf.differentiable (by simp)) b y v
  rw [he]
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  have hdir : ContDiff ℝ ∞ (fun y => fderiv ℝ f y v) :=
    hdf.clm_apply (contDiff_const : ContDiff ℝ ∞ (fun _ : Spatial.EuclideanSpace3 => v))
  exact centered_real_direction _ (hdir.differentiable (by simp)) b x v

lemma pekar_centered_real_profile (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) :
    (fun x : Spatial.EuclideanSpace3 =>
      (pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u)
        (x + pekarMinimizerBarycenter u)).re) =
      fun x => pekarRadialElectronProfile u ‖x‖ := by
  funext x
  apply congrArg Complex.re (pekarMinimizerRepresentative_radial u hmass henergy hpos
    (x + pekarMinimizerBarycenter u)
    (‖x‖ • momentumAxis 2 + pekarMinimizerBarycenter u) ?_)
  simp only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg x), momentumAxis_norm, mul_one]

/-- Exact radial second-order equation with μ=−3e(1), for positive radii. -/
theorem pekarRadialElectronProfile_second_euler (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    {r : ℝ} (hr : 0 < r) :
    deriv (deriv (pekarRadialElectronProfile u)) r +
      2 / r * deriv (pekarRadialElectronProfile u) r =
      (-3 * pekarMassEnergy 1 - pekarRadialPotentialProfile u r) *
        pekarRadialElectronProfile u r := by
  let f := SobolevRealWeakSpace.toComplex u
  let b := pekarMinimizerBarycenter u
  let x : Spatial.EuclideanSpace3 := r • momentumAxis 2
  have hreal := SobolevRealWeakSpace.coordinate_ae_real u (SobolevMultiIndex.zero 1)
  have hs := (pekar_real_minimizer_smooth f hmass henergy hreal).1
  have hn : ‖x‖ = r := by
    simp only [x, norm_smul, Real.norm_eq_abs, abs_of_pos hr, momentumAxis_norm, mul_one]
  have hx : x ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hr)
  have ht : pekarBarrierLaplacian
      (fun y : Spatial.EuclideanSpace3 => (pekarMinimizerRepresentative f (y + b)).re) x =
      (pekarClassicalLaplacian f (x + b)).re := by
    unfold pekarBarrierLaplacian pekarClassicalLaplacian
    simp_rw [centered_real_second _ hs b x]
    simp only [Fin.sum_univ_three, Complex.add_re]
  have he := congrArg Complex.re
    (pekar_real_minimizer_classical_euler f hmass henergy hreal (x + b))
  have him := pekarMinimizerRepresentative_im f hmass hreal hpos (x + b)
  simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, him, mul_zero] at he
  rw [← ht, pekar_centered_real_profile u hmass henergy hpos,
    pekarRadialComposition_laplacian _
      (pekarRadialElectronProfile_contDiff u hmass henergy) x hx, hn] at he
  change -(deriv (deriv (pekarRadialElectronProfile u)) r +
      2 / r * deriv (pekarRadialElectronProfile u) r) +
      (-3 * pekarMassEnergy 1) * pekarRadialElectronProfile u r =
      pekarRadialPotentialProfile u r * pekarRadialElectronProfile u r at he
  linarith

/-- The ordinary flux ODE, derived from the original weak Euler equation. -/
theorem pekarRadialElectronProfile_flux_hasDerivAt (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => s ^ 2 * deriv (pekarRadialElectronProfile u) s)
      (r ^ 2 * (-3 * pekarMassEnergy 1 - pekarRadialPotentialProfile u r) *
        pekarRadialElectronProfile u r) r := by
  have hQ' : ContDiff ℝ ∞ (deriv (pekarRadialElectronProfile u)) :=
    (contDiff_infty_iff_deriv.mp (pekarRadialElectronProfile_contDiff u hmass henergy)).2
  have hd := ((hasDerivAt_id r).pow 2).mul
    (((hQ'.differentiable (by simp)) r).hasDerivAt)
  simp only [Pi.pow_apply, id_eq] at hd
  convert hd using 1 <;> first | rfl | skip
  simp only [id_eq, Nat.cast_ofNat, pow_one]
  calc
    _ = r ^ 2 * (deriv (deriv (pekarRadialElectronProfile u)) r +
        2 / r * deriv (pekarRadialElectronProfile u) r) := by
      rw [pekarRadialElectronProfile_second_euler u hmass henergy hpos hr]
      ring
    _ = _ := by
      field_simp [hr.ne']
      <;> ring

end Spatial.Analysis
