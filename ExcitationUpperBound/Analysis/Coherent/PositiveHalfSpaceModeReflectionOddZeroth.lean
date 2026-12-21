import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeReflectionOddBridge
import ExcitationUpperBound.Analysis.Radial.OddSobolevNorm

/-! Odd H¹ vectors are already determined by their restricted zeroth L²
coordinate: the exact half-space L² norm split and odd reflection recover
the full zeroth coordinate, then uniqueness of weak derivatives applies. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_odd_eq_of_restricted_zeroth_eq
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (g k : SobolevWeakSpace 1)
    (hg : sobolevOrthogonalIsometry (normalReflection n) g = -g)
    (hk : sobolevOrthogonalIsometry (normalReflection n) k = -k)
    (he : halfSpaceL2Restriction n (g.val (SobolevMultiIndex.zero 1)) =
      halfSpaceL2Restriction n (k.val (SobolevMultiIndex.zero 1))) :
    g = k := by
  let a := g.val (SobolevMultiIndex.zero 1)
  let b := k.val (SobolevMultiIndex.zero 1)
  have ha : orthogonalPullback (normalReflection n) a = -a := by
    have h := congrArg (fun w : SobolevWeakSpace 1 =>
      w.val (SobolevMultiIndex.zero 1)) hg
    rw [sobolevOrthogonalIsometry_zero] at h
    exact h
  have hb : orthogonalPullback (normalReflection n) b = -b := by
    have h := congrArg (fun w : SobolevWeakSpace 1 =>
      w.val (SobolevMultiIndex.zero 1)) hk
    rw [sobolevOrthogonalIsometry_zero] at h
    exact h
  have hhalf : halfSpaceL2Restriction n (a - b) = 0 := by
    rw [map_sub, he, sub_self]
  have hodd : orthogonalPullback (normalReflection n) (a - b) = -(a - b) := by
    rw [map_sub, ha, hb]
    abel
  have hs := halfSpaceL2_norm_sq_split n hn (a - b)
  change ‖a - b‖ ^ 2 =
      ‖halfSpaceL2Restriction n (a - b)‖ ^ 2 +
        ‖halfSpaceL2Restriction n
          (orthogonalPullback (normalReflection n) (a - b))‖ ^ 2 at hs
  rw [hhalf, hodd, map_neg, hhalf, norm_zero, norm_neg] at hs
  simp only [norm_zero, zero_pow, zero_add] at hs
  have hz : ‖a - b‖ = 0 := by nlinarith [norm_nonneg (a - b)]
  have hab : a = b := sub_eq_zero.mp (norm_eq_zero.mp hz)
  exact sobolevWeakSpace_zeroth_injective 1 hab

end Spatial.Analysis
