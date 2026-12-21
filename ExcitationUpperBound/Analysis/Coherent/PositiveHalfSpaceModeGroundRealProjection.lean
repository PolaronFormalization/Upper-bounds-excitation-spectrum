import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundFormCompact
import ExcitationUpperBound.Analysis.HalfSpaceCoreApproximation

/-! Continuous coordinatewise real projection on the actual restricted
four-coordinate half-space Sobolev ambient space. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

private def halfSpaceRealCoordinateProjection (n : Spatial.EuclideanSpace3) :
    Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).restrict
      (positiveNormalHalfSpace n)) →L[ℝ]
    Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).restrict
      (positiveNormalHalfSpace n)) :=
  (Complex.ofRealCLM.comp Complex.reCLM).compLpL 2
    ((volume : Measure Spatial.EuclideanSpace3).restrict (positiveNormalHalfSpace n))

def halfSpaceRealProjection (n : Spatial.EuclideanSpace3) :
    HalfSpaceSobolevAmbient n →L[ℝ] HalfSpaceSobolevAmbient n :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun β : SobolevMultiIndex 1 =>
      (halfSpaceRealCoordinateProjection n).comp
        (PiLp.proj (𝕜 := ℝ) 2
          (fun _ : SobolevMultiIndex 1 =>
            Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).restrict
              (positiveNormalHalfSpace n))) β)))

@[simp] theorem halfSpaceRealProjection_apply
    (n : Spatial.EuclideanSpace3) (v : HalfSpaceSobolevAmbient n)
    (β : SobolevMultiIndex 1) :
    halfSpaceRealProjection n v β = halfSpaceRealCoordinateProjection n (v β) := rfl

theorem halfSpaceRealProjection_coordinate_ae
    (n : Spatial.EuclideanSpace3) (v : HalfSpaceSobolevAmbient n)
    (β : SobolevMultiIndex 1) :
    (halfSpaceRealProjection n v β) =ᵐ[
      (volume : Measure Spatial.EuclideanSpace3).restrict
        (positiveNormalHalfSpace n)]
      (fun x => (((v β x).re : ℝ) : ℂ)) := by
  rw [halfSpaceRealProjection_apply]
  exact (Complex.ofRealCLM.comp Complex.reCLM).coeFn_compLpL (v β)

end Spatial.Analysis
