import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeReflectionOddProjection

/-! The coordinatewise real projection is idempotent, and it leaves the
restricted zeroth coordinate of the literal positive mode unchanged. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_realProjection_idempotent
    (n : Spatial.EuclideanSpace3) (v : HalfSpaceSobolevAmbient n) :
    halfSpaceRealProjection n (halfSpaceRealProjection n v) =
      halfSpaceRealProjection n v := by
  ext β : 1
  apply Lp.ext
  have h₁ := halfSpaceRealProjection_coordinate_ae n
    (halfSpaceRealProjection n v) β
  have h₂ := halfSpaceRealProjection_coordinate_ae n v β
  filter_upwards [h₁, h₂] with x h₁ h₂
  rw [h₁, h₂]
  simp

theorem positiveHalfSpaceGround_modeProjection_zeroth
    (n : Spatial.EuclideanSpace3) :
    (halfSpaceRealProjection n
      (halfSpaceSobolevRestriction n (positiveHalfSpaceModeSobolev n)))
        (SobolevMultiIndex.zero 1) =
      (halfSpaceSobolevRestriction n (positiveHalfSpaceModeSobolev n))
        (SobolevMultiIndex.zero 1) := by
  apply Lp.ext
  let v := halfSpaceSobolevRestriction n (positiveHalfSpaceModeSobolev n)
  have hp := halfSpaceRealProjection_coordinate_ae n v (SobolevMultiIndex.zero 1)
  have hr := LpToLpRestrictCLM_coeFn ℂ (positiveNormalHalfSpace n)
    ((positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1))
  have hm := ae_restrict_of_ae (s := positiveNormalHalfSpace n)
    (positiveHalfSpaceModeSobolev_zeroth_ae n)
  filter_upwards [hp, hr, hm] with x hp hr hm
  change (halfSpaceRealProjection n v (SobolevMultiIndex.zero 1)) x =
    (v (SobolevMultiIndex.zero 1)) x
  rw [hp]
  have hrep : (v (SobolevMultiIndex.zero 1)) x =
      positiveHalfSpaceModeRepresentative n x := by
    have hr' : (v (SobolevMultiIndex.zero 1)) x =
        ((positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1)) x := by
      change (v (SobolevMultiIndex.zero 1)) x =
        ((positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1)) x at hr
      exact hr
    exact hr'.trans hm
  rw [hrep]
  apply Complex.ext <;> simp [positiveHalfSpaceModeRepresentative_im n x]

end Spatial.Analysis
