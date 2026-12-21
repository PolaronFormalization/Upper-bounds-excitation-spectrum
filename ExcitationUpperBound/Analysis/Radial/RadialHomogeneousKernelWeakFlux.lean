import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelClassical
import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelIntegralEquation
import ExcitationUpperBound.Pekar.UnitChoquardCrossTesting

/-! A genuine smooth radial weak homogeneous solution satisfies the literal
radial flux equation. The classical PDE is derived from compact tests. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace Spatial.Analysis

/-- The ordinary scalar trace of a spatial real radial function. -/
def radialHomogeneousProfile (P : Spatial.EuclideanSpace3 → ℝ) (r : ℝ) : ℝ :=
  P (r • momentumAxis 2)

lemma radialHomogeneousProfile_contDiff (P : Spatial.EuclideanSpace3 → ℝ)
    (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (radialHomogeneousProfile P) := by
  have hc : ContDiff ℝ ∞ (fun r : ℝ => r • momentumAxis 2) := by fun_prop
  exact hP.comp hc

lemma radialHomogeneousProfile_radial (P : Spatial.EuclideanSpace3 → ℝ)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → P x = P y) (x : Spatial.EuclideanSpace3) :
    P x = radialHomogeneousProfile P ‖x‖ := by
  apply hrad
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), momentumAxis_norm, mul_one]

/-- Actual weak data imply the classical homogeneous radial flux. The only
smoothness hypothesis is that of the spatial representative in the source
lemma; no kernel regularity theorem is assumed. -/
theorem radialHomogeneous_weak_flux
    (P : Spatial.EuclideanSpace3 → ℝ) (hP : ContDiff ℝ ∞ P)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → P x = P y)
    (h : SobolevWeakSpace 1)
    (hh : h.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (P x : ℂ)))
    (f : Spatial.OnePhonon)
    (hf : f =ᵐ[volume] (fun x => pekarUnitChoquardPotential x *
      h.val (SobolevMultiIndex.zero 1) x -
      (radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile (radialHomogeneousProfile P) ‖x‖ : ℂ)))
    (hweak : WeakLaplacianEquation 1 (h.val (SobolevMultiIndex.zero 1)) f)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => t ^ 2 * deriv (radialHomogeneousProfile P) t)
      (r ^ 2 * ((1 - (pekarUnitChoquardPotential (r • momentumAxis 2)).re) *
        radialHomogeneousProfile P r + radialHomogeneousVolterraTerm
          pekarUnitChoquardRadialProfile (radialHomogeneousProfile P) r)) r := by
  let v := radialHomogeneousProfile P
  let W : Spatial.EuclideanSpace3 → ℝ := fun x =>
    radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v ‖x‖
  let F : Spatial.EuclideanSpace3 → ℂ := fun x => pekarUnitChoquardPotential x * (P x : ℂ) - (W x : ℂ)
  have hv : ContDiff ℝ ∞ v := radialHomogeneousProfile_contDiff P hP
  have hW : Continuous W :=
    (radialHomogeneousVolterraTerm_continuousOn _ _
      pekarUnitChoquardRadialProfile_continuous hv.continuous).comp_continuous continuous_norm
        (fun x => norm_nonneg x)
  have hF : Continuous F :=
    (pekarUnitChoquardPotential_continuous.mul (Complex.ofRealCLM.continuous.comp hP.continuous)).sub
      (Complex.ofRealCLM.continuous.comp hW)
  have hfF : f =ᵐ[volume] F := by
    filter_upwards [hf, hh] with x hx hy
    rw [hx, hy]
  have heq := classicalLaplacian_eq_of_weak 1 (h.val (SobolevMultiIndex.zero 1)) f
    (fun x => (P x : ℂ)) F (Complex.ofRealCLM.contDiff.comp hP) hF hh hfF hweak
  let x := r • momentumAxis 2
  have hxn : ‖x‖ = r := by
    simp only [x, norm_smul, Real.norm_eq_abs, abs_of_pos hr, momentumAxis_norm, mul_one]
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hxn]; exact hr.ne')
  have hfn : P = fun y => v ‖y‖ := funext (radialHomogeneousProfile_radial P hrad)
  have hLap : spatialClassicalLaplacian (fun y => (P y : ℂ)) x =
      ((deriv (deriv v) r + 2 / r * deriv v r : ℝ) : ℂ) := by
    rw [spatialClassicalLaplacian_ofReal P hP, hfn,
      pekarRadialComposition_laplacian v hv x hx, hxn]
  have he := heq x
  rw [hLap] at he
  have hPx : P x = v r := by
    rw [hfn]
    change v ‖x‖ = v r
    rw [hxn]
  change -((deriv (deriv v) r + 2 / r * deriv v r : ℝ) : ℂ) +
      (1 : ℂ) * (P x : ℂ) = pekarUnitChoquardPotential x * (P x : ℂ) -
        (radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v ‖x‖ : ℂ) at he
  rw [hPx, hxn] at he
  have her := congrArg Complex.re he
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, one_mul] at her
  have hsecond : deriv (deriv v) r + 2 / r * deriv v r =
      (1 - (pekarUnitChoquardPotential x).re) * v r +
        radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v r := by linarith
  have hv' := (contDiff_infty_iff_deriv.mp hv).2
  have hd := ((hasDerivAt_id r).pow 2).mul (((hv'.differentiable (by simp)) r).hasDerivAt)
  have hfun : (id ^ 2 * deriv v) = (fun t : ℝ => t ^ 2 * deriv v t) := by
    funext t
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
  rw [hfun] at hd
  have hd' : HasDerivAt (fun t : ℝ => t ^ 2 * deriv v t)
      (2 * r * deriv v r + r ^ 2 * deriv (deriv v) r) r := by
    simpa only [Pi.mul_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using hd
  have hcoef : 2 * r * deriv v r + r ^ 2 * deriv (deriv v) r =
      r ^ 2 * ((1 - (pekarUnitChoquardPotential x).re) * v r +
        radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v r) := by
    calc
      _ = r ^ 2 * (deriv (deriv v) r + 2 / r * deriv v r) := by
        field_simp [hr.ne']
        <;> ring
      _ = _ := by rw [hsecond]
  rw [hcoef] at hd'
  exact hd'

end Spatial.Analysis
