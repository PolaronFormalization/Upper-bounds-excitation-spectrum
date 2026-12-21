import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelDilationDomain

/-! The actual H¹ dilation response has precisely the radial representative
2q+rq'. Differentiating a positive scalar curve avoids any fictitious
norm derivative at the spatial origin. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology
namespace Spatial.Analysis

private lemma unit_dilation_curve_derivative (x : Spatial.EuclideanSpace3) :
    HasDerivAt (fun t : ℝ => pekarUnitChoquardRepresentative (t • x))
      (fderiv ℝ pekarUnitChoquardRepresentative x x) (1 : ℝ) := by
  have hline : HasDerivAt (fun t : ℝ => t • x) x (1 : ℝ) := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hdiff : Differentiable ℝ pekarUnitChoquardRepresentative :=
    pekarUnitChoquardRepresentative_contDiff.differentiable (by simp)
  have hd := (hdiff ((1 : ℝ) • x)).hasFDerivAt.comp_hasDerivAt (1 : ℝ) hline
  simpa only [one_smul, Function.comp_def] using hd

private lemma unit_radial_curve_derivative (x : Spatial.EuclideanSpace3) :
    HasDerivAt (fun t : ℝ => (pekarUnitChoquardRadialProfile (t * ‖x‖) : ℂ))
      ((deriv pekarUnitChoquardRadialProfile ‖x‖ * ‖x‖ : ℝ) : ℂ) (1 : ℝ) := by
  have hmul : HasDerivAt (fun t : ℝ => t * ‖x‖) ‖x‖ (1 : ℝ) := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id (1 : ℝ)).mul_const ‖x‖
  have hdiff : Differentiable ℝ pekarUnitChoquardRadialProfile :=
    pekarUnitChoquardRadialProfile_contDiff.differentiable (by simp)
  have hq := ((hdiff ((1 : ℝ) * ‖x‖)).hasDerivAt).comp (1 : ℝ) hmul
  simp only [one_mul] at hq
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ) hq
  exact hc

lemma pekarUnitChoquard_radial_euler_derivative (x : Spatial.EuclideanSpace3) :
    fderiv ℝ pekarUnitChoquardRepresentative x x =
      ((deriv pekarUnitChoquardRadialProfile ‖x‖ * ‖x‖ : ℝ) : ℂ) := by
  have he : (fun t : ℝ => pekarUnitChoquardRepresentative (t • x)) =ᶠ[𝓝 (1 : ℝ)]
      (fun t => (pekarUnitChoquardRadialProfile (t * ‖x‖) : ℂ)) := by
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [pekarUnitChoquardRepresentative_radial_profile, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  exact (unit_dilation_curve_derivative x).unique ((unit_radial_curve_derivative x).congr_of_eventuallyEq he)

lemma pekarUnitDilationRepresentative_radial (x : Spatial.EuclideanSpace3) :
    pekarUnitDilationRepresentative x = (pekarUnitDilationRadialProfile ‖x‖ : ℂ) := by
  have hx : x = ∑ j : Fin 3, x j • momentumAxis j := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, momentumAxis]
      using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x).symm
  have hsum : (∑ j : Fin 3, (x j : ℂ) *
      fderiv ℝ pekarUnitChoquardRepresentative x (momentumAxis j)) =
      fderiv ℝ pekarUnitChoquardRepresentative x x := by
    calc
      _ = fderiv ℝ pekarUnitChoquardRepresentative x
          (∑ j : Fin 3, x j • momentumAxis j) := by
        rw [map_sum]
        simp only [map_smul, Complex.real_smul]
      _ = _ := congrArg (fun v => fderiv ℝ pekarUnitChoquardRepresentative x v) hx.symm
  rw [pekarUnitDilationRepresentative_apply, hsum, pekarUnitChoquard_radial_euler_derivative,
    pekarUnitChoquardRepresentative_radial_profile]
  simp only [pekarUnitDilationRadialProfile, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

lemma pekarUnitDilationSobolev_radial_ae :
    pekarUnitDilationSobolev.val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => (pekarUnitDilationRadialProfile ‖x‖ : ℂ)) :=
  pekarUnitDilationSobolev_zeroth_ae.trans
    (Eventually.of_forall pekarUnitDilationRepresentative_radial)

end Spatial.Analysis
