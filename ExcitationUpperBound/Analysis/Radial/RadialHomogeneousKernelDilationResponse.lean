import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelDilationPotential

/-! Differentiate the actual radial ground equation and substitute the
proved Coulomb dilation identity. This is the scalar L₊R=−2q identity,
without a distributional differentiation assumption. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology
namespace Spatial.Analysis

lemma pekarUnitDilationRadialProfile_deriv (r : ℝ) :
    deriv pekarUnitDilationRadialProfile r = 3 * deriv pekarUnitChoquardRadialProfile r +
      r * deriv (deriv pekarUnitChoquardRadialProfile) r := by
  have hq := pekarUnitChoquardRadialProfile_contDiff
  have hq' := (contDiff_infty_iff_deriv.mp hq).2
  have hd := ((((hq.differentiable (by simp)) r).hasDerivAt).const_mul 2).add
    ((hasDerivAt_id r).mul (((hq'.differentiable (by simp)) r).hasDerivAt))
  have he : (fun t : ℝ => 2 * pekarUnitChoquardRadialProfile t + t * deriv pekarUnitChoquardRadialProfile t) =
      pekarUnitDilationRadialProfile := rfl
  change HasDerivAt (fun t : ℝ => 2 * pekarUnitChoquardRadialProfile t +
    t * deriv pekarUnitChoquardRadialProfile t) _ r at hd
  rw [he] at hd
  rw [hd.deriv]
  simp only [id_eq, one_mul]
  ring

lemma pekarUnitDilationRadialProfile_second_deriv (r : ℝ) :
    deriv (deriv pekarUnitDilationRadialProfile) r =
      4 * deriv (deriv pekarUnitChoquardRadialProfile) r +
        r * deriv (deriv (deriv pekarUnitChoquardRadialProfile)) r := by
  have hq' := (contDiff_infty_iff_deriv.mp pekarUnitChoquardRadialProfile_contDiff).2
  have hq'' := (contDiff_infty_iff_deriv.mp hq').2
  have he : deriv pekarUnitDilationRadialProfile = fun t =>
      3 * deriv pekarUnitChoquardRadialProfile t +
        t * deriv (deriv pekarUnitChoquardRadialProfile) t :=
    funext pekarUnitDilationRadialProfile_deriv
  rw [he]
  have hd := ((((hq'.differentiable (by simp)) r).hasDerivAt).const_mul 3).add
    ((hasDerivAt_id r).mul (((hq''.differentiable (by simp)) r).hasDerivAt))
  change HasDerivAt (fun t : ℝ => 3 * deriv pekarUnitChoquardRadialProfile t +
    t * deriv (deriv pekarUnitChoquardRadialProfile) t) _ r at hd
  rw [hd.deriv]
  simp only [id_eq, one_mul]
  ring

/-- The genuine differentiated radial ground equation at each r>0. -/
lemma pekarUnitChoquardRadialProfile_differentiated_equation {r : ℝ} (hr : 0 < r) :
    deriv (deriv (deriv pekarUnitChoquardRadialProfile)) r +
      2 / r * deriv (deriv pekarUnitChoquardRadialProfile) r -
      2 / r ^ 2 * deriv pekarUnitChoquardRadialProfile r =
      (1 - pekarUnitChoquardRadialPotential r) * deriv pekarUnitChoquardRadialProfile r -
        deriv pekarUnitChoquardRadialPotential r * pekarUnitChoquardRadialProfile r := by
  let q := pekarUnitChoquardRadialProfile
  let V := pekarUnitChoquardRadialPotential
  have hq := pekarUnitChoquardRadialProfile_contDiff
  have hq' := (contDiff_infty_iff_deriv.mp hq).2
  have hq'' := (contDiff_infty_iff_deriv.mp hq').2
  have hi : HasDerivAt (fun s : ℝ => 2 / s) (-2 / r ^ 2) r := by
    have h := (hasDerivAt_const r (2 : ℝ)).div (hasDerivAt_id r) hr.ne'
    have hfun : ((fun _ : ℝ => (2 : ℝ)) / id) = (fun s : ℝ => 2 / s) := by
      funext s
      rfl
    rw [hfun] at h
    simpa only [id_eq, zero_mul, mul_one, zero_sub] using h
  have hleft : HasDerivAt (fun s : ℝ => deriv (deriv q) s + 2 / s * deriv q s)
      (deriv (deriv (deriv q)) r + 2 / r * deriv (deriv q) r -
        2 / r ^ 2 * deriv q r) r := by
    have hd := (((hq''.differentiable (by simp)) r).hasDerivAt).add
      (hi.mul (((hq'.differentiable (by simp)) r).hasDerivAt))
    convert hd using 1
    simp only [q, Pi.add_apply, Pi.mul_apply]
    ring
  have hVd : HasDerivAt V (deriv V r) r :=
    (pekarUnitChoquardRadialPotential_hasDerivAt hr).differentiableAt.hasDerivAt
  have hright : HasDerivAt (fun s : ℝ => (1 - V s) * q s)
      ((1 - V r) * deriv q r - deriv V r * q r) r := by
    have hd := ((hasDerivAt_const r (1 : ℝ)).sub hVd).mul
      (((hq.differentiable (by simp)) r).hasDerivAt)
    convert hd using 1
    simp only [q, Pi.sub_apply, Pi.mul_apply]
    ring
  have he : (fun s : ℝ => deriv (deriv q) s + 2 / s * deriv q s) =ᶠ[𝓝 r]
      (fun s => (1 - V s) * q s) := by
    filter_upwards [lt_mem_nhds hr] with s hs
    exact pekarUnitChoquardRadialProfile_second_equation hs
  exact hleft.unique (hright.congr_of_eventuallyEq he)

/-- Literal radial L₊ applied to the actual dilation response is −2q. -/
theorem pekarUnitDilation_linearized_radial {r : ℝ} (hr : 0 < r) :
    -deriv (deriv pekarUnitDilationRadialProfile) r - 2 / r * deriv pekarUnitDilationRadialProfile r +
      (1 - pekarUnitChoquardRadialPotential r) * pekarUnitDilationRadialProfile r -
      2 * pekarUnitChoquardRadialProfile r *
        (coulombPotential (fun y => ((pekarUnitChoquardRadialProfile ‖y‖ *
          pekarUnitDilationRadialProfile ‖y‖ : ℝ) : ℂ)) (r • momentumAxis 2)).re =
      -2 * pekarUnitChoquardRadialProfile r := by
  let q := pekarUnitChoquardRadialProfile
  let V := pekarUnitChoquardRadialPotential
  have h₀ : deriv (deriv q) r + 2 / r * deriv q r - (1 - V r) * q r = 0 := by
    have h := pekarUnitChoquardRadialProfile_second_equation hr
    change deriv (deriv q) r + 2 / r * deriv q r = (1 - V r) * q r at h
    linarith
  have h₁ : deriv (deriv (deriv q)) r + 2 / r * deriv (deriv q) r - 2 / r ^ 2 * deriv q r -
      ((1 - V r) * deriv q r - deriv V r * q r) = 0 := by
    have h := pekarUnitChoquardRadialProfile_differentiated_equation hr
    change deriv (deriv (deriv q)) r + 2 / r * deriv (deriv q) r - 2 / r ^ 2 * deriv q r =
      (1 - V r) * deriv q r - deriv V r * q r at h
    linarith
  rw [pekarUnitDilationRadialProfile_second_deriv, pekarUnitDilationRadialProfile_deriv,
    pekarUnitDilation_coulomb_radial hr]
  change -(4 * deriv (deriv q) r + r * deriv (deriv (deriv q)) r) -
      2 / r * (3 * deriv q r + r * deriv (deriv q) r) +
      (1 - V r) * (2 * q r + r * deriv q r) -
      2 * q r * (V r + r / 2 * deriv V r) = -2 * q r
  calc
    _ = -r * (deriv (deriv (deriv q)) r + 2 / r * deriv (deriv q) r - 2 / r ^ 2 * deriv q r -
          ((1 - V r) * deriv q r - deriv V r * q r)) -
        4 * (deriv (deriv q) r + 2 / r * deriv q r - (1 - V r) * q r) - 2 * q r := by
      field_simp [hr.ne']
      <;> ring
    _ = _ := by rw [h₀, h₁]; ring

end Spatial.Analysis
