import ExcitationUpperBound.Analysis.Sobolev.SobolevNormalPolarization
import ExcitationUpperBound.Analysis.Sobolev.SobolevLatticeAbs

/-! All original weak coordinates of polarization are the actual max/min
coordinates on the two sides. The graph-level lattice identity handles contact
sets without introducing another derivative selection argument. -/
noncomputable section
open Classical
open MeasureTheory Set Filter
namespace Spatial.Analysis

lemma normalPolarizationAbsMask_coordinate_ae (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (u : SobolevRealWeakSpace 1) (β : SobolevMultiIndex 1) :
    (sobolevRealAbs (normalPolarizationMask n hn u)).val β =ᵐ[volume]
      (positiveNormalHalfSpace n).indicator
        ((sobolevRealAbs (u - sobolevRealOrthogonalIsometry (normalReflection n) u)).val β) := by
  let d := u - sobolevRealOrthogonalIsometry (normalReflection n) u
  let p := normalPolarizationMask n hn u
  have hp (γ : SobolevMultiIndex 1) : p.val γ =ᵐ[volume]
      (positiveNormalHalfSpace n).indicator (d.val γ) := by
    rw [normalPolarizationMask_coordinate]
    exact positiveHalfSpaceLp_ae n (d.val γ)
  obtain ⟨o, rfl⟩ := sobolevOrderOneIndexEquiv.surjective β
  cases o with
  | none =>
    change (sobolevRealAbs p).val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (positiveNormalHalfSpace n).indicator ((sobolevRealAbs d).val (SobolevMultiIndex.zero 1))
    filter_upwards [sobolevRealAbs_zeroth_ae p, sobolevRealAbs_zeroth_ae d,
      hp (SobolevMultiIndex.zero 1)] with x ha hb hc
    by_cases hx : x ∈ positiveNormalHalfSpace n
    · rw [Set.indicator_of_mem hx] at hc ⊢
      rw [ha, hc, hb]
    · rw [Set.indicator_of_notMem hx] at hc ⊢
      rw [ha, hc]
      simp
  | some j =>
    change (sobolevRealAbs p).val (sobolevFirstIndex j) =ᵐ[volume]
      (positiveNormalHalfSpace n).indicator ((sobolevRealAbs d).val (sobolevFirstIndex j))
    filter_upwards [sobolevRealAbs_first_ae p j, sobolevRealAbs_first_ae d j,
      hp (SobolevMultiIndex.zero 1), hp (sobolevFirstIndex j)] with x ha hb hc hd
    by_cases hx : x ∈ positiveNormalHalfSpace n
    · rw [Set.indicator_of_mem hx] at hc hd ⊢
      rw [ha, hc, hd, hb]
    · rw [Set.indicator_of_notMem hx] at hc hd ⊢
      rw [ha, hd, mul_zero]

/-- The coordinate statement includes the value and each genuine weak first derivative. -/
theorem sobolevNormalPolarization_coordinate_ae (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (u : SobolevRealWeakSpace 1) (β : SobolevMultiIndex 1) :
    (sobolevNormalPolarization n hn u).val β =ᵐ[volume]
      (fun x => if x ∈ positiveNormalHalfSpace n then
        (sobolevMax u (sobolevRealOrthogonalIsometry (normalReflection n) u)).val β x
      else (sobolevMin u (sobolevRealOrthogonalIsometry (normalReflection n) u)).val β x) := by
  let R := sobolevRealOrthogonalIsometry (normalReflection n)
  have he : (sobolevMax u (R u)).val β =
      (sobolevMin u (R u)).val β + (sobolevRealAbs (u - R u)).val β :=
    congrArg (fun g : SobolevRealWeakSpace 1 => g.val β) (sobolevMax_eq_min_add_abs u (R u))
  have hmax : (sobolevMax u (R u)).val β =ᵐ[volume]
      (fun x => (sobolevMin u (R u)).val β x + (sobolevRealAbs (u - R u)).val β x) := by
    rw [he]
    exact Lp.coeFn_add _ _
  have hw : (sobolevNormalPolarization n hn u).val β =ᵐ[volume]
      (fun x => (sobolevMin u (R u)).val β x +
        (sobolevRealAbs (normalPolarizationMask n hn u)).val β x) :=
    Lp.coeFn_add _ _
  filter_upwards [hmax, hw, normalPolarizationAbsMask_coordinate_ae n hn u β] with x hm hw ha
  by_cases hx : x ∈ positiveNormalHalfSpace n
  · rw [if_pos hx, hw, ha, Set.indicator_of_mem hx]
    exact hm.symm
  · rw [if_neg hx, hw, ha, Set.indicator_of_notMem hx, add_zero]

end Spatial.Analysis
