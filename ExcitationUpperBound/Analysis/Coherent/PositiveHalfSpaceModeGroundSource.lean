import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundLocalEnergy

/-! The compact Euler test multiplies the positive mode to the literal
square of the real trial on the open half-space. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem positiveHalfSpaceGroundSquare_mul_mode
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n)
    (x : Spatial.EuclideanSpace3) (hx : x ∈ positiveNormalHalfSpace n) :
    positiveHalfSpaceGroundSquareFunction n φ x *
      (positiveHalfSpaceModeRepresentative n x).re = (φ.val.val x).re ^ 2 := by
  have hp : (positiveHalfSpaceModeRepresentative n x).re ≠ 0 :=
    (positiveHalfSpaceModeRepresentative_pos n hx).ne'
  simp only [positiveHalfSpaceGroundSquareFunction, if_pos hx]
  field_simp [hp]

theorem positiveHalfSpaceGroundRatio_mul_mode
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n)
    (x : Spatial.EuclideanSpace3) (hx : x ∈ positiveNormalHalfSpace n) :
    positiveHalfSpaceGroundRatioFunction n φ x *
      (positiveHalfSpaceModeRepresentative n x).re = (φ.val.val x).re := by
  have hp : (positiveHalfSpaceModeRepresentative n x).re ≠ 0 :=
    (positiveHalfSpaceModeRepresentative_pos n hx).ne'
  simp only [positiveHalfSpaceGroundRatioFunction, if_pos hx]
  field_simp [hp]

end Spatial.Analysis
