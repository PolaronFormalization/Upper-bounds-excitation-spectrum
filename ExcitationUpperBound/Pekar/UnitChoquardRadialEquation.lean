import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelIntegrability
import ExcitationUpperBound.Pekar.UnitChoquardEquation
import ExcitationUpperBound.Analysis.Coherent.ClassicalRealLaplacian

/-! The actual unit-Choquard radial flux equation follows from its derived
all-point PDE and the verified ordinary radial Laplacian formula. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

lemma pekarUnitChoquardRadialProfile_contDiff : ContDiff ℝ ∞ pekarUnitChoquardRadialProfile := by
  have hc : ContDiff ℝ ∞ (fun r : ℝ => r • momentumAxis 2) := by fun_prop
  exact Complex.reCLM.contDiff.comp (pekarUnitChoquardRepresentative_contDiff.comp hc)

lemma pekarUnitChoquardRadialProfile_pos (r : ℝ) : 0 < pekarUnitChoquardRadialProfile r :=
  pekarUnitChoquardRepresentative_re_pos _

lemma pekarUnitChoquardRadialProfile_second_equation {r : ℝ} (hr : 0 < r) :
    deriv (deriv pekarUnitChoquardRadialProfile) r +
      2 / r * deriv pekarUnitChoquardRadialProfile r =
      (1 - (pekarUnitChoquardPotential (r • momentumAxis 2)).re) *
        pekarUnitChoquardRadialProfile r := by
  let x : Spatial.EuclideanSpace3 := r • momentumAxis 2
  have hxn : ‖x‖ = r := by
    simp only [x, norm_smul, Real.norm_eq_abs, abs_of_pos hr, momentumAxis_norm, mul_one]
  have hx : x ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hxn
    linarith
  have hfn : pekarUnitChoquardRepresentative = fun y : Spatial.EuclideanSpace3 =>
      (pekarUnitChoquardRadialProfile ‖y‖ : ℂ) :=
    funext pekarUnitChoquardRepresentative_radial_profile
  have hreal : ContDiff ℝ ∞ (fun y : Spatial.EuclideanSpace3 => pekarUnitChoquardRadialProfile ‖y‖) := by
    have he : (fun y => (pekarUnitChoquardRepresentative y).re) =
        (fun y => pekarUnitChoquardRadialProfile ‖y‖) := by
      funext y
      rw [pekarUnitChoquardRepresentative_radial_profile, Complex.ofReal_re]
    rw [← he]
    exact Complex.reCLM.contDiff.comp pekarUnitChoquardRepresentative_contDiff
  have hLap : spatialClassicalLaplacian pekarUnitChoquardRepresentative x =
      ((deriv (deriv pekarUnitChoquardRadialProfile) r +
        2 / r * deriv pekarUnitChoquardRadialProfile r : ℝ) : ℂ) := by
    rw [hfn, spatialClassicalLaplacian_ofReal _ hreal,
      pekarRadialComposition_laplacian _ pekarUnitChoquardRadialProfile_contDiff x hx, hxn]
  have he := pekarUnitChoquard_classical_equation x
  rw [hLap, pekarUnitChoquardRepresentative_radial_profile, hxn] at he
  have her := congrArg Complex.re he
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, mul_zero, sub_zero] at her
  change _ = (1 - (pekarUnitChoquardPotential x).re) * pekarUnitChoquardRadialProfile r
  linarith

lemma pekarUnitChoquardRadialProfile_flux {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => t ^ 2 * deriv pekarUnitChoquardRadialProfile t)
      (r ^ 2 * ((1 - (pekarUnitChoquardPotential (r • momentumAxis 2)).re) *
        pekarUnitChoquardRadialProfile r)) r := by
  have hq' := (contDiff_infty_iff_deriv.mp pekarUnitChoquardRadialProfile_contDiff).2
  have hd := ((hasDerivAt_id r).pow 2).mul (((hq'.differentiable (by simp)) r).hasDerivAt)
  have hfun : (id ^ 2 * deriv pekarUnitChoquardRadialProfile) =
      (fun t : ℝ => t ^ 2 * deriv pekarUnitChoquardRadialProfile t) := by
    funext t
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
  rw [hfun] at hd
  have he := pekarUnitChoquardRadialProfile_second_equation hr
  have hcoef : 2 * r * deriv pekarUnitChoquardRadialProfile r +
      r ^ 2 * deriv (deriv pekarUnitChoquardRadialProfile) r =
      r ^ 2 * ((1 - (pekarUnitChoquardPotential (r • momentumAxis 2)).re) *
        pekarUnitChoquardRadialProfile r) := by
    calc
      _ = r ^ 2 * (deriv (deriv pekarUnitChoquardRadialProfile) r +
          2 / r * deriv pekarUnitChoquardRadialProfile r) := by
        field_simp [hr.ne']
        <;> ring
      _ = _ := by rw [he]
  have hd' : HasDerivAt (fun t : ℝ => t ^ 2 * deriv pekarUnitChoquardRadialProfile t)
      (2 * r * deriv pekarUnitChoquardRadialProfile r +
        r ^ 2 * deriv (deriv pekarUnitChoquardRadialProfile) r) r := by
    simpa only [Pi.mul_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub,
      pow_one, mul_one] using hd
  rw [hcoef] at hd'
  exact hd'

end Spatial.Analysis
