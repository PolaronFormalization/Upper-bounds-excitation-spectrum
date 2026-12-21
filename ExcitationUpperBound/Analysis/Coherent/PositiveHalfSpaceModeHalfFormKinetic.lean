import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfFormOddSobolev

/-! Separate mass and kinetic half-space splits, extracted from the actual
odd H¹ norm identity without assuming coordinatewise derivative parity. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

lemma oddSobolev_mass_norm_sq_halfSpace
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (g : SobolevWeakSpace 1)
    (hodd : sobolevOrthogonalIsometry (normalReflection n) g = -g) :
    ‖g.val (SobolevMultiIndex.zero 1)‖ ^ 2 =
      2 * ‖halfSpaceL2Restriction n (g.val (SobolevMultiIndex.zero 1))‖ ^ 2 := by
  have hzero : orthogonalPullback (normalReflection n)
      (g.val (SobolevMultiIndex.zero 1)) =
      -g.val (SobolevMultiIndex.zero 1) := by
    calc
      _ = (sobolevOrthogonalIsometry (normalReflection n) g).val
          (SobolevMultiIndex.zero 1) :=
        (sobolevOrthogonalIsometry_zero (normalReflection n) g).symm
      _ = (-g).val (SobolevMultiIndex.zero 1) :=
        congrArg (fun h : SobolevWeakSpace 1 => h.val (SobolevMultiIndex.zero 1)) hodd
      _ = _ := rfl
  have hs := halfSpaceL2_norm_sq_split n hn (g.val (SobolevMultiIndex.zero 1))
  rw [hzero, map_neg, norm_neg] at hs
  linarith

lemma oddSobolev_gradient_norm_sq_halfSpace
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (g : SobolevWeakSpace 1)
    (hodd : sobolevOrthogonalIsometry (normalReflection n) g = -g) :
    (∑ j : Fin 3, ‖g.val (sobolevFirstIndex j)‖ ^ 2) =
      2 * ∑ j : Fin 3,
        ‖halfSpaceL2Restriction n (g.val (sobolevFirstIndex j))‖ ^ 2 := by
  have hs := oddSobolev_norm_sq n hn g hodd
  rw [sobolevWeakSpace_norm_sq, sum_sobolevOrderOneIndex,
    halfSpaceSobolevAmbient_norm_sq] at hs
  change ‖g.val (SobolevMultiIndex.zero 1)‖ ^ 2 +
      (∑ j : Fin 3, ‖g.val (sobolevFirstIndex j)‖ ^ 2) =
    2 * (‖halfSpaceL2Restriction n (g.val (SobolevMultiIndex.zero 1))‖ ^ 2 +
      ∑ j : Fin 3,
        ‖halfSpaceL2Restriction n (g.val (sobolevFirstIndex j))‖ ^ 2) at hs
  have hz := oddSobolev_mass_norm_sq_halfSpace n hn g hodd
  linarith

end Spatial.Analysis
