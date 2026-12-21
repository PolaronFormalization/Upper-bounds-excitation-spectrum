import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundRealOddExtension

/-! The actual bounded odd inverse gives a continuous normalized real
half-space quadratic form on the existing fixed-real H¹₀ domain. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

def positiveHalfSpaceGround_realOddExtension
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n) : SobolevRealWeakSpace 1 :=
  ⟨(((oddHalfSpaceEquiv n hn).symm v.val).val).val,
    positiveHalfSpaceGround_oddInverse_real n hn v⟩

theorem continuous_positiveHalfSpaceGround_realOddExtension
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    Continuous (positiveHalfSpaceGround_realOddExtension n hn) := by
  have hc : Continuous (fun v : HalfSpaceRealZeroBoundarySpace n =>
      (((oddHalfSpaceEquiv n hn).symm v.val).val).val) :=
    (continuous_subtype_val.comp continuous_subtype_val).comp
      ((oddHalfSpaceEquiv n hn).symm.continuous.comp continuous_subtype_val)
  exact hc.subtype_mk _

def positiveHalfSpaceGround_realForm
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n) : ℝ :=
  (1 / 2 : ℝ) * unitLinearizedRealForm
    (positiveHalfSpaceGround_realOddExtension n hn v)
    (positiveHalfSpaceGround_realOddExtension n hn v)

theorem continuous_positiveHalfSpaceGround_realForm
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    Continuous (positiveHalfSpaceGround_realForm n hn) := by
  unfold positiveHalfSpaceGround_realForm
  exact continuous_const.mul
    (continuous_positiveHalfSpaceGround_full_realForm_diagonal.comp
      (continuous_positiveHalfSpaceGround_realOddExtension n hn))

theorem positiveHalfSpaceGround_realOddExtension_norm_sq
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n) :
    ‖positiveHalfSpaceGround_realOddExtension n hn v‖ ^ 2 =
      2 * ‖v.val‖ ^ 2 := by
  exact oddHalfSpaceLinearEquiv_symm_norm_sq n hn v.val

end Spatial.Analysis
