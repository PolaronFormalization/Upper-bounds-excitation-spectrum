import StrongCoupling.Spatial.Analysis.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The fixed radial mollifier and cutoff of blueprint `CompactTestFunctions`.
These use its explicit scalar formulas; generic bump-function choice only
specifies central symmetry, so cannot supply the required radiality.
-/
noncomputable section
open MeasureTheory Set
open scoped Topology ContDiff
namespace Spatial.Analysis

/-- The explicit nonnegative unit-ball profile in the blueprint. -/
def radialTestSeed (x : Spatial.EuclideanSpace3) : ℝ := expNegInvGlue (1 - ‖x‖ ^ 2)

theorem radialTestSeed_contDiff : ContDiff ℝ ∞ radialTestSeed :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem radialTestSeed_nonneg (x : Spatial.EuclideanSpace3) : 0 ≤ radialTestSeed x :=
  expNegInvGlue.nonneg _

theorem radialTestSeed_support : tsupport radialTestSeed ⊆
    Metric.closedBall (0 : Spatial.EuclideanSpace3) 1 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have harg : 0 < 1 - ‖x‖ ^ 2 := by
    by_contra h
    exact hx (expNegInvGlue.zero_of_nonpos (le_of_not_gt h))
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg x]

theorem radialTestSeed_hasCompactSupport : HasCompactSupport radialTestSeed :=
  (isCompact_closedBall (0 : Spatial.EuclideanSpace3) 1).of_isClosed_subset
    (isClosed_tsupport _) radialTestSeed_support

/-- A positive finite normalization, defined using the fixed spatial volume. -/
def radialTestMass : ℝ := ∫ x, radialTestSeed x ∂volume

theorem radialTestMass_pos : 0 < radialTestMass := by
  apply radialTestSeed_contDiff.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    radialTestSeed_hasCompactSupport radialTestSeed_nonneg (x := 0)
  have h := (expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 by norm_num)).ne'
  simpa [radialTestSeed] using h

/-- The normalized radial mollifier with support in the closed unit ball. -/
def unitRadialMollifier (x : Spatial.EuclideanSpace3) : ℝ :=
  radialTestMass⁻¹ * radialTestSeed x

theorem unitRadialMollifier_contDiff : ContDiff ℝ ∞ unitRadialMollifier :=
  contDiff_const.mul radialTestSeed_contDiff

theorem unitRadialMollifier_nonneg (x : Spatial.EuclideanSpace3) :
    0 ≤ unitRadialMollifier x :=
  mul_nonneg (inv_nonneg.mpr radialTestMass_pos.le) (radialTestSeed_nonneg x)

theorem unitRadialMollifier_support : tsupport unitRadialMollifier ⊆
    Metric.closedBall (0 : Spatial.EuclideanSpace3) 1 := by
  exact (tsupport_mul_subset_right : tsupport (fun x => radialTestMass⁻¹ * radialTestSeed x) ⊆
    tsupport radialTestSeed).trans radialTestSeed_support

theorem unitRadialMollifier_hasCompactSupport : HasCompactSupport unitRadialMollifier :=
  (isCompact_closedBall (0 : Spatial.EuclideanSpace3) 1).of_isClosed_subset
    (isClosed_tsupport _) unitRadialMollifier_support

theorem unitRadialMollifier_integrable : Integrable unitRadialMollifier volume :=
  unitRadialMollifier_contDiff.continuous.integrable_of_hasCompactSupport
    unitRadialMollifier_hasCompactSupport

theorem unitRadialMollifier_integral : (∫ x, unitRadialMollifier x ∂volume) = 1 := by
  unfold unitRadialMollifier
  rw [integral_const_mul]
  exact inv_mul_cancel₀ radialTestMass_pos.ne'

theorem unitRadialMollifier_radial {x y : Spatial.EuclideanSpace3} (h : ‖x‖ = ‖y‖) :
    unitRadialMollifier x = unitRadialMollifier y := by
  simp only [unitRadialMollifier, radialTestSeed, h]

/-- The blueprint's fixed cutoff, one on the closed unit ball and zero
outside the open ball of radius two. -/
def unitSpatialCutoff (x : Spatial.EuclideanSpace3) : ℝ :=
  Real.smoothTransition ((4 - ‖x‖ ^ 2) / 3)

theorem unitSpatialCutoff_contDiff : ContDiff ℝ ∞ unitSpatialCutoff :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 3)

theorem unitSpatialCutoff_nonneg (x : Spatial.EuclideanSpace3) :
    0 ≤ unitSpatialCutoff x := Real.smoothTransition.nonneg _

theorem unitSpatialCutoff_le_one (x : Spatial.EuclideanSpace3) :
    unitSpatialCutoff x ≤ 1 := Real.smoothTransition.le_one _

theorem unitSpatialCutoff_eq_one {x : Spatial.EuclideanSpace3} (hx : ‖x‖ ≤ 1) :
    unitSpatialCutoff x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hm := mul_nonneg (sub_nonneg.mpr hx)
    (show 0 ≤ 1 + ‖x‖ by linarith [norm_nonneg x])
  nlinarith

theorem unitSpatialCutoff_eq_zero {x : Spatial.EuclideanSpace3} (hx : 2 ≤ ‖x‖) :
    unitSpatialCutoff x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hm := mul_nonneg (sub_nonneg.mpr hx)
    (show 0 ≤ ‖x‖ + 2 by linarith [norm_nonneg x])
  nlinarith

theorem unitSpatialCutoff_support : tsupport unitSpatialCutoff ⊆
    Metric.closedBall (0 : Spatial.EuclideanSpace3) 2 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hx (unitSpatialCutoff_eq_zero (le_of_lt (lt_of_not_ge h)))

theorem unitSpatialCutoff_hasCompactSupport : HasCompactSupport unitSpatialCutoff :=
  (isCompact_closedBall (0 : Spatial.EuclideanSpace3) 2).of_isClosed_subset
    (isClosed_tsupport _) unitSpatialCutoff_support

theorem unitSpatialCutoff_radial {x y : Spatial.EuclideanSpace3} (h : ‖x‖ = ‖y‖) :
    unitSpatialCutoff x = unitSpatialCutoff y := by simp only [unitSpatialCutoff, h]

end Spatial.Analysis
