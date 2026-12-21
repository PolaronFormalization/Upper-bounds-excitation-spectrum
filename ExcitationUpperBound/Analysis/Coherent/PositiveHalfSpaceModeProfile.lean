import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelDecay
import ExcitationUpperBound.Analysis.HalfSpaceSobolevDomain

/-! The literal radial translation-mode formula is positive on the open
half-space and odd under its reflection. Derivative and weak-equation
identifications are separate statements. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

def positiveHalfSpaceModeProfile (n x : Spatial.EuclideanSpace3) : ℝ :=
  -deriv pekarUnitChoquardRadialProfile ‖x‖ * ⟪n, x⟫_ℝ / ‖x‖

lemma positiveHalfSpaceModeProfile_pos (n : Spatial.EuclideanSpace3)
    {x : Spatial.EuclideanSpace3} (hx : x ∈ positiveNormalHalfSpace n) :
    0 < positiveHalfSpaceModeProfile n x := by
  change 0 < ⟪n, x⟫_ℝ at hx
  have hx0 : x ≠ 0 := by
    intro h
    simpa only [h, inner_zero_right, lt_self_iff_false] using hx
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  exact div_pos (mul_pos (neg_pos.mpr
    (pekarUnitChoquardRadialProfile_deriv_neg hn)) hx) hn

lemma positiveHalfSpaceModeProfile_odd (n : Spatial.EuclideanSpace3)
    (hn : ‖n‖ = 1) (x : Spatial.EuclideanSpace3) :
    positiveHalfSpaceModeProfile n (normalReflection n x) =
      -positiveHalfSpaceModeProfile n x := by
  have hc : ⟪n, normalReflection n x⟫_ℝ = -⟪n, x⟫_ℝ := by
    rw [normalReflection_apply n hn, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hn]
    ring
  unfold positiveHalfSpaceModeProfile
  rw [(normalReflection n).norm_map, hc]
  ring

lemma positiveHalfSpaceModeProfile_ne_zero (n : Spatial.EuclideanSpace3)
    {x : Spatial.EuclideanSpace3} (hx : x ∈ positiveNormalHalfSpace n) :
    positiveHalfSpaceModeProfile n x ≠ 0 := (positiveHalfSpaceModeProfile_pos n hx).ne'

end Spatial.Analysis
