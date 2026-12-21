import ExcitationUpperBound.Pekar.ClassicalKineticEnergy
import ExcitationUpperBound.Pekar.PhaseGradient
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The actual complex minimizer has one constant phase. The nonnegative
phase-gradient defect is proved to vanish using the original kinetic energies. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

private lemma fderiv_complex_ofReal_apply {r : Spatial.EuclideanSpace3 → ℝ}
    {x : Spatial.EuclideanSpace3} (hr : DifferentiableAt ℝ r x)
    (a : Spatial.EuclideanSpace3) :
    fderiv ℝ (fun y => (r y : ℂ)) x a = (fderiv ℝ r x a : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp x hr.hasFDerivAt
  have he := congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℂ => L a) h.fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] using he

/-- Every complex normalized minimizer is the original positive real modulus
minimizer times one constant unit complex phase, both as L² classes and at
every point of the already chosen smooth representatives. -/
theorem exists_pekar_minimizer_constant_phase (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    ∃ (v : SobolevRealWeakSpace 1) (θ : ℝ),
      ‖v.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 ∧
      pekarElectronEnergy (SobolevRealWeakSpace.toComplex v) = pekarMassEnergy 1 ∧
      (∀ x, 0 < (pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex v) x).re) ∧
      (∀ x, (pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex v) x).im = 0) ∧
      u.val (SobolevMultiIndex.zero 1) =
        Complex.exp ((θ : ℂ) * Complex.I) • v.val (SobolevMultiIndex.zero 1) ∧
      ∀ x, pekarMinimizerRepresentative u x =
        Complex.exp ((θ : ℂ) * Complex.I) *
          pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex v) x := by
  obtain ⟨v, hm, he, hkin, hψsmooth, hψpos, hψnorm, z, hz, hznorm, hfactor⟩ :=
    exists_pekar_smooth_modulus_quotient u hmass henergy
  let w := SobolevRealWeakSpace.toComplex v
  let U := pekarMinimizerRepresentative u
  let ψ := pekarMinimizerRepresentative w
  let r := fun x => (ψ x).re
  have hU : ContDiff ℝ ∞ U := (pekar_complex_minimizer_smooth u hmass henergy).1
  have hψ : ContDiff ℝ ∞ ψ := hψsmooth
  have hr : ContDiff ℝ ∞ r := Complex.reCLM.contDiff.comp hψ
  have hrpos (x : Spatial.EuclideanSpace3) : 0 < r x := hψpos x
  have hψreal : ψ = (fun x => (r x : ℂ)) := by
    funext x
    change ψ x = ((ψ x).re : ℂ)
    have hn : ψ x = (‖U x‖ : ℂ) := hψnorm x
    rw [hn]
    rfl
  have hUfactor : U = (fun x => r x • z x) := by
    funext x
    change pekarMinimizerRepresentative u x = r x • z x
    rw [hfactor x]
    change ψ x * z x = r x • z x
    rw [hψreal, Complex.real_smul]
  have hpoint (x : Spatial.EuclideanSpace3) (j : Fin 3) :
      ‖fderiv ℝ U x (momentumAxis j)‖ ^ 2 =
        ‖fderiv ℝ ψ x (momentumAxis j)‖ ^ 2 +
          (r x) ^ 2 * ‖fderiv ℝ z x (momentumAxis j)‖ ^ 2 := by
    have hψd : ‖fderiv ℝ ψ x (momentumAxis j)‖ ^ 2 =
        (fderiv ℝ r x (momentumAxis j)) ^ 2 := by
      rw [hψreal, fderiv_complex_ofReal_apply (hr.differentiable (by simp) x),
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hUfactor, hψd]
    exact (hr.differentiable (by simp) x).norm_fderiv_smul_sq_of_norm_one
      (hz.differentiable (by simp) x) hznorm (momentumAxis j)
  let X := fun x => ∑ j : Fin 3, ‖fderiv ℝ U x (momentumAxis j)‖ ^ 2
  let Y := fun x => ∑ j : Fin 3, ‖fderiv ℝ ψ x (momentumAxis j)‖ ^ 2
  have hdecomp (x : Spatial.EuclideanSpace3) :
      X x = Y x + (r x) ^ 2 * ∑ j : Fin 3, ‖fderiv ℝ z x (momentumAxis j)‖ ^ 2 := by
    change (∑ j : Fin 3, ‖fderiv ℝ U x (momentumAxis j)‖ ^ 2) = _
    simp_rw [hpoint x]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hXint : Integrable X volume :=
    integrable_finsetSum Finset.univ (fun j _ =>
      integrable_pekarMinimizerRepresentative_first_sq u hmass henergy j)
  have hYint : Integrable Y volume :=
    integrable_finsetSum Finset.univ (fun j _ =>
      integrable_pekarMinimizerRepresentative_first_sq w hm he j)
  have hXcont : Continuous X := by
    apply continuous_finsetSum
    intro j _
    exact (((hU.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2)
  have hYcont : Continuous Y := by
    apply continuous_finsetSum
    intro j _
    exact (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2)
  have hnonneg (x : Spatial.EuclideanSpace3) : 0 ≤ X x - Y x := by
    rw [hdecomp x]
    have hsum : 0 ≤ ∑ j : Fin 3, ‖fderiv ℝ z x (momentumAxis j)‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    nlinarith [mul_nonneg (sq_nonneg (r x)) hsum]
  have hintzero : (∫ x, X x - Y x) = 0 := by
    rw [integral_sub hXint hYint]
    have hx : (∫ x, X x) = sobolevGradientNorm u ^ 2 :=
      integral_pekarMinimizerRepresentative_gradient_sq u hmass henergy
    have hy : (∫ x, Y x) = sobolevGradientNorm w ^ 2 :=
      integral_pekarMinimizerRepresentative_gradient_sq w hm he
    have hkin' : sobolevGradientNorm w ^ 2 = sobolevGradientNorm u ^ 2 := hkin
    rw [hx, hy, hkin']
    ring
  have hae : (fun x => X x - Y x) =ᵐ[volume] (fun _ => (0 : ℝ)) :=
    (integral_eq_zero_iff_of_nonneg hnonneg (hXint.sub hYint)).mp hintzero
  have hevery : (fun x => X x - Y x) = (fun _ => (0 : ℝ)) :=
    continuous_eq_of_ae_eq_volume (hXcont.sub hYcont) continuous_const hae
  have haxes (x : Spatial.EuclideanSpace3) (j : Fin 3) :
      fderiv ℝ z x (momentumAxis j) = 0 := by
    have hzero := congrFun hevery x
    have hprod : (r x) ^ 2 * ∑ i : Fin 3, ‖fderiv ℝ z x (momentumAxis i)‖ ^ 2 = 0 := by
      rw [hdecomp x] at hzero
      linarith
    have hsum : (∑ i : Fin 3, ‖fderiv ℝ z x (momentumAxis i)‖ ^ 2) = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 (ne_of_gt (hrpos x)))
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      sq_nonneg ‖fderiv ℝ z x (momentumAxis i)‖)).mp hsum j (Finset.mem_univ j)
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (fderiv ℝ z x (momentumAxis j))]
  have hzconstant := constant_of_coordinate_fderiv_eq_zero z (hz.differentiable (by simp)) haxes
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff (z 0)).mp (hznorm 0)
  have hfinal (x : Spatial.EuclideanSpace3) : U x =
      Complex.exp ((θ : ℂ) * Complex.I) * ψ x := by
    have hf : U x = ψ x * z x := hfactor x
    rw [hf, hzconstant x, ← hθ]
    exact mul_comm _ _
  have hclass : u.val (SobolevMultiIndex.zero 1) =
      Complex.exp ((θ : ℂ) * Complex.I) • v.val (SobolevMultiIndex.zero 1) := by
    apply Lp.ext
    filter_upwards [pekarMinimizerRepresentative_ae u hmass henergy,
      pekarMinimizerRepresentative_ae w hm he,
      Lp.coeFn_smul (Complex.exp ((θ : ℂ) * Complex.I)) (v.val (SobolevMultiIndex.zero 1))]
      with x hux hvx hs
    simp only [Pi.smul_apply] at hs
    rw [hs, hux]
    change U x = Complex.exp ((θ : ℂ) * Complex.I) • v.val (SobolevMultiIndex.zero 1) x
    change v.val (SobolevMultiIndex.zero 1) x = ψ x at hvx
    rw [hvx, smul_eq_mul]
    exact hfinal x
  refine ⟨v, θ, hm, he, hψpos, ?_, hclass, hfinal⟩
  intro x
  change (ψ x).im = 0
  rw [hψreal]
  rfl

end Spatial.Analysis
