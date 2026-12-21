import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeProfile
import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelDilationDomain

/-! Identification of the positive radial formula with the actual classical
directional derivative of the unit-Choquard electron, away from the origin. -/
noncomputable section
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

private lemma unit_norm_hasFDerivAt {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Spatial.EuclideanSpace3 => ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hh := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hfun : (fun y : Spatial.EuclideanSpace3 => Real.sqrt (‖y‖ ^ 2)) =
      (fun y => ‖y‖) := by
    funext y
    exact Real.sqrt_sq (norm_nonneg y)
  rw [hfun] at hh
  convert hh using 1
  ext v
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, Real.sqrt_sq (norm_nonneg x),
    smul_eq_mul]
  field_simp [norm_ne_zero_iff.mpr hx]
  simp only [two_smul]
  ring

lemma pekarUnitChoquard_directional_radial {x : Spatial.EuclideanSpace3}
    (hx : x ≠ 0) (n : Spatial.EuclideanSpace3) :
    fderiv ℝ pekarUnitChoquardRepresentative x n =
      ((deriv pekarUnitChoquardRadialProfile ‖x‖ * ⟪n, x⟫_ℝ / ‖x‖ : ℝ) : ℂ) := by
  have hq := ((pekarUnitChoquardRadialProfile_contDiff.differentiable (by simp)) ‖x‖).hasDerivAt
  have hd := hq.comp_hasFDerivAt x (unit_norm_hasFDerivAt hx)
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x hd
  have he : (fun y : Spatial.EuclideanSpace3 =>
      Complex.ofRealCLM (pekarUnitChoquardRadialProfile ‖y‖)) =
      pekarUnitChoquardRepresentative := by
    funext y
    exact (pekarUnitChoquardRepresentative_radial_profile y).symm
  change HasFDerivAt (fun y : Spatial.EuclideanSpace3 =>
    Complex.ofRealCLM (pekarUnitChoquardRadialProfile ‖y‖)) _ x at hc
  rw [← he, hc.fderiv]
  change ((deriv pekarUnitChoquardRadialProfile ‖x‖ *
    (‖x‖⁻¹ * ⟪x, n⟫_ℝ) : ℝ) : ℂ) = _
  rw [real_inner_comm x n]
  congr 1
  ring

lemma positiveHalfSpaceModeProfile_eq_neg_derivative (n : Spatial.EuclideanSpace3)
    {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) :
    (positiveHalfSpaceModeProfile n x : ℂ) =
      -fderiv ℝ pekarUnitChoquardRepresentative x n := by
  rw [pekarUnitChoquard_directional_radial hx]
  unfold positiveHalfSpaceModeProfile
  push_cast
  ring

lemma pekarUnitChoquard_neg_directional_pos (n : Spatial.EuclideanSpace3)
    {x : Spatial.EuclideanSpace3} (hx : x ∈ positiveNormalHalfSpace n) :
    0 < (-fderiv ℝ pekarUnitChoquardRepresentative x n).re := by
  have hx0 : x ≠ 0 := by
    intro he
    change 0 < ⟪n, x⟫_ℝ at hx
    simpa only [he, inner_zero_right, lt_self_iff_false] using hx
  rw [← positiveHalfSpaceModeProfile_eq_neg_derivative n hx0, Complex.ofReal_re]
  exact positiveHalfSpaceModeProfile_pos n hx

end Spatial.Analysis
