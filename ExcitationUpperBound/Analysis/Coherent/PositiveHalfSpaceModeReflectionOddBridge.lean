import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundStateIdentity
import ExcitationUpperBound.Analysis.Sobolev.SobolevRealOrthogonal

/-! Real odd full-space H¹ vectors restrict into the actual fixed-real
zero-boundary graph, and the bounded inverse of odd restriction recovers
the original vector in the original real weak Sobolev space. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_realRestriction_fixed
    (n : Spatial.EuclideanSpace3) (h : SobolevRealWeakSpace 1) :
    halfSpaceRealProjection n
      (halfSpaceSobolevRestriction n (SobolevRealWeakSpace.toComplex h)) =
      halfSpaceSobolevRestriction n (SobolevRealWeakSpace.toComplex h) := by
  ext β : 1
  apply Lp.ext
  let v := halfSpaceSobolevRestriction n (SobolevRealWeakSpace.toComplex h)
  have hp := halfSpaceRealProjection_coordinate_ae n v β
  have hr := LpToLpRestrictCLM_coeFn ℂ (positiveNormalHalfSpace n) (h.val β)
  have hh := ae_restrict_of_ae (s := positiveNormalHalfSpace n)
    (SobolevRealWeakSpace.coordinate_ae_real h β)
  filter_upwards [hp, hr, hh] with x hp hr hh
  change (halfSpaceRealProjection n v β) x = (v β) x
  rw [hp]
  have hr' : (v β) x = (h.val β) x := by
    change (v β) x = (h.val β) x at hr
    exact hr
  have hi : ((v β) x).im = 0 := by rw [hr']; exact hh
  apply Complex.ext <;> simp [hi]

def positiveHalfSpaceGround_realOddRestriction
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (h : SobolevRealWeakSpace 1)
    (hodd : sobolevRealOrthogonalIsometry (normalReflection n) h = -h) :
    HalfSpaceRealZeroBoundarySpace n := by
  have hc : sobolevOrthogonalIsometry (normalReflection n)
      (SobolevRealWeakSpace.toComplex h) =
      -SobolevRealWeakSpace.toComplex h := by
    apply Subtype.ext
    change (sobolevRealOrthogonalIsometry (normalReflection n) h).val = (-h).val
    exact congrArg (fun w : SobolevRealWeakSpace 1 => w.val) hodd
  exact ⟨⟨halfSpaceSobolevRestriction n (SobolevRealWeakSpace.toComplex h),
      odd_sobolev_restriction_mem_zeroBoundaryGraph n hn _ hc⟩,
    positiveHalfSpaceGround_realRestriction_fixed n h⟩

theorem positiveHalfSpaceGround_realOddExtension_restrict
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (h : SobolevRealWeakSpace 1)
    (hodd : sobolevRealOrthogonalIsometry (normalReflection n) h = -h) :
    positiveHalfSpaceGround_realOddExtension n hn
      (positiveHalfSpaceGround_realOddRestriction n hn h hodd) = h := by
  have hc : sobolevOrthogonalIsometry (normalReflection n)
      (SobolevRealWeakSpace.toComplex h) =
      -SobolevRealWeakSpace.toComplex h := by
    apply Subtype.ext
    change (sobolevRealOrthogonalIsometry (normalReflection n) h).val = (-h).val
    exact congrArg (fun w : SobolevRealWeakSpace 1 => w.val) hodd
  let g : ↥(oddSobolevGraph n) :=
    ⟨SobolevRealWeakSpace.toComplex h, (mem_oddSobolevGraph_iff n _).mpr hc⟩
  have heq : (oddHalfSpaceEquiv n hn).symm
      (positiveHalfSpaceGround_realOddRestriction n hn h hodd).val = g := by
    apply (oddHalfSpaceEquiv n hn).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  apply Subtype.ext
  exact congrArg (fun w : ↥(oddSobolevGraph n) => w.val.val) heq

end Spatial.Analysis
