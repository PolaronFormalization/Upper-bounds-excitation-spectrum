import ExcitationUpperBound.Analysis.Sobolev.SobolevRealHalfSpace
import ExcitationUpperBound.Analysis.Sobolev.SobolevLattice
import ExcitationUpperBound.Analysis.HalfSpacePolarizationFunction

/-! Actual polarization on the original real H¹ graph: min(u,u∘s) plus
the modulus of the proved positive-side zero extension of u−u∘s. -/
noncomputable section
open MeasureTheory Set Filter
namespace Spatial.Analysis

lemma sobolevRealNormalReflection_involutive (n : Spatial.EuclideanSpace3)
    (u : SobolevRealWeakSpace 1) :
    sobolevRealOrthogonalIsometry (normalReflection n)
      (sobolevRealOrthogonalIsometry (normalReflection n) u) = u := by
  apply Subtype.ext
  change (sobolevOrthogonalPullback (normalReflection n)
    (sobolevOrthogonalPullback (normalReflection n) (SobolevRealWeakSpace.toComplex u))).val =
      (SobolevRealWeakSpace.toComplex u).val
  exact congrArg (fun v : SobolevWeakSpace 1 => v.val)
    (sobolevOrthogonalPullback_symm_apply (normalReflection n) (SobolevRealWeakSpace.toComplex u))

lemma sobolevRealNormalDifference_odd (n : Spatial.EuclideanSpace3)
    (u : SobolevRealWeakSpace 1) :
    sobolevRealOrthogonalIsometry (normalReflection n)
      (u - sobolevRealOrthogonalIsometry (normalReflection n) u) =
      -(u - sobolevRealOrthogonalIsometry (normalReflection n) u) := by
  rw [map_sub, sobolevRealNormalReflection_involutive]
  abel

def normalPolarizationMask (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (u : SobolevRealWeakSpace 1) : SobolevRealWeakSpace 1 :=
  (exists_realOddSobolev_positiveHalfSpace n hn
    (u - sobolevRealOrthogonalIsometry (normalReflection n) u)
    (sobolevRealNormalDifference_odd n u)).choose

lemma normalPolarizationMask_coordinate (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (u : SobolevRealWeakSpace 1) (β : SobolevMultiIndex 1) :
    (normalPolarizationMask n hn u).val β =
      positiveHalfSpaceLp n ((u - sobolevRealOrthogonalIsometry (normalReflection n) u).val β) :=
  (exists_realOddSobolev_positiveHalfSpace n hn
    (u - sobolevRealOrthogonalIsometry (normalReflection n) u)
    (sobolevRealNormalDifference_odd n u)).choose_spec β

def sobolevNormalPolarization (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (u : SobolevRealWeakSpace 1) : SobolevRealWeakSpace 1 :=
  sobolevMin u (sobolevRealOrthogonalIsometry (normalReflection n) u) +
    sobolevRealAbs (normalPolarizationMask n hn u)

private lemma min_add_abs_sub (a b : ℝ) : min a b + |a - b| = max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

lemma sobolevNormalPolarization_zeroth_ae (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (u : SobolevRealWeakSpace 1) :
    (sobolevNormalPolarization n hn u).val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => (halfSpacePolarization n 0
        (fun y => (u.val (SobolevMultiIndex.zero 1) y).re) x : ℂ)) := by
  let R := sobolevRealOrthogonalIsometry (normalReflection n)
  let p := normalPolarizationMask n hn u
  have hp := positiveHalfSpaceLp_ae n ((u - R u).val (SobolevMultiIndex.zero 1))
  rw [← normalPolarizationMask_coordinate n hn u (SobolevMultiIndex.zero 1)] at hp
  have hr : (R u).val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => u.val (SobolevMultiIndex.zero 1) (normalReflection n x)) := by
    rw [sobolevRealOrthogonalIsometry_zero]
    exact orthogonalPullback_ae _ _
  filter_upwards [Lp.coeFn_add ((sobolevMin u (R u)).val (SobolevMultiIndex.zero 1))
      ((sobolevRealAbs p).val (SobolevMultiIndex.zero 1)),
    sobolevMin_zeroth_ae u (R u), sobolevRealAbs_zeroth_ae p, hp,
    Lp.coeFn_sub (u.val (SobolevMultiIndex.zero 1)) ((R u).val (SobolevMultiIndex.zero 1)),
    hr] with x hw hmin hab hp hd hr
  change ((sobolevMin u (R u)).val (SobolevMultiIndex.zero 1) +
    (sobolevRealAbs p).val (SobolevMultiIndex.zero 1)) x = _
  change (u - R u).val (SobolevMultiIndex.zero 1) x = _ at hd
  change p.val (SobolevMultiIndex.zero 1) x =
    (affinePositiveHalfSpace n 0).indicator
      ((u - R u).val (SobolevMultiIndex.zero 1)) x at hp
  simp only [Pi.sub_apply] at hd
  rw [hw, Pi.add_apply, hmin, hab, hp]
  by_cases hx : x ∈ affinePositiveHalfSpace n 0
  · rw [Set.indicator_of_mem hx, hd, Complex.sub_re, hr]
    change ((min (u.val (SobolevMultiIndex.zero 1) x).re
      (u.val (SobolevMultiIndex.zero 1) (normalReflection n x)).re : ℝ) : ℂ) +
      ((|(u.val (SobolevMultiIndex.zero 1) x).re -
        (u.val (SobolevMultiIndex.zero 1) (normalReflection n x)).re| : ℝ) : ℂ) = _
    rw [← Complex.ofReal_add, min_add_abs_sub]
    simp only [halfSpacePolarization, if_pos hx, halfSpaceReflection_apply,
      zero_smul, sub_zero, add_zero]
  · rw [Set.indicator_of_notMem hx, Complex.zero_re, abs_zero, Complex.ofReal_zero, add_zero, hr]
    simp only [halfSpacePolarization, if_neg hx, halfSpaceReflection_apply,
      zero_smul, sub_zero, add_zero]

end Spatial.Analysis
