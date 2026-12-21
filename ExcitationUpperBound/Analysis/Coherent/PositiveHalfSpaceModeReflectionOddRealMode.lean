import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeReflectionOddRealProjection

/-! The literal positive translation mode has an actual representative in
the original fixed-real H¹ graph: project its H¹₀ restriction, take the
bounded real odd inverse, then identify it with the existing mode using
odd restricted-zeroth uniqueness. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

def positiveHalfSpaceGround_modeRealPoint
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    HalfSpaceRealZeroBoundarySpace n :=
  ⟨⟨halfSpaceRealProjection n
      (halfSpaceSobolevRestriction n (positiveHalfSpaceModeSobolev n)),
      positiveHalfSpaceGround_realProjection_mem_zeroBoundary n
        ⟨halfSpaceSobolevRestriction n (positiveHalfSpaceModeSobolev n),
          positiveHalfSpaceModeSobolev_mem_zeroBoundary n hn⟩⟩,
    positiveHalfSpaceGround_realProjection_idempotent n _⟩

def positiveHalfSpaceGround_realMode
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    SobolevRealWeakSpace 1 :=
  positiveHalfSpaceGround_realOddExtension n hn
    (positiveHalfSpaceGround_modeRealPoint n hn)

theorem positiveHalfSpaceGround_realMode_toComplex
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    SobolevRealWeakSpace.toComplex (positiveHalfSpaceGround_realMode n hn) =
      positiveHalfSpaceModeSobolev n := by
  let v := positiveHalfSpaceGround_modeRealPoint n hn
  let g := positiveHalfSpaceGround_realMode n hn
  have hodd : sobolevOrthogonalIsometry (normalReflection n)
      (SobolevRealWeakSpace.toComplex g) =
      -SobolevRealWeakSpace.toComplex g := by
    exact (mem_oddSobolevGraph_iff n _).mp
      (((oddHalfSpaceEquiv n hn).symm v.val).property)
  have hres : halfSpaceSobolevRestriction n
      (SobolevRealWeakSpace.toComplex g) =
      halfSpaceRealProjection n
        (halfSpaceSobolevRestriction n (positiveHalfSpaceModeSobolev n)) := by
    have he := congrArg (fun w : HalfSpaceZeroBoundarySpace n => w.val)
      ((oddHalfSpaceEquiv n hn).apply_symm_apply v.val)
    exact he
  have hzero := congrArg (fun w : HalfSpaceSobolevAmbient n =>
    w (SobolevMultiIndex.zero 1)) hres
  rw [positiveHalfSpaceGround_modeProjection_zeroth n] at hzero
  exact positiveHalfSpaceGround_odd_eq_of_restricted_zeroth_eq n hn _ _
    hodd (positiveHalfSpaceModeSobolev_odd n hn) hzero

end Spatial.Analysis
