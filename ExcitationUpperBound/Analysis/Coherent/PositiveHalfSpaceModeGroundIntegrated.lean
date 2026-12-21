import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundDirectional
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundRealEquation

/-! The literal compact ground-state algebra and the real mode equation,
integrated over the same positive half-space. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_integrated_directional
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n)
    (j : Fin 3) :
    (∫ x in positiveNormalHalfSpace n,
      (fderiv ℝ (fun y => (φ.val.val y).re) x (momentumAxis j)) ^ 2 -
      (fderiv ℝ (fun y => (positiveHalfSpaceModeRepresentative n y).re) x
        (momentumAxis j)) *
      (fderiv ℝ (positiveHalfSpaceGroundSquareFunction n φ) x
        (momentumAxis j))) =
      ∫ x in positiveNormalHalfSpace n,
        ((positiveHalfSpaceModeRepresentative n x).re) ^ 2 *
          (fderiv ℝ (positiveHalfSpaceGroundRatioFunction n φ) x
            (momentumAxis j)) ^ 2 := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x =>
    positiveHalfSpaceGround_directional_identity n φ j x)

theorem positiveHalfSpaceGround_integrated_real_equation
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    (∫ x in positiveNormalHalfSpace n,
      positiveHalfSpaceGroundSquareFunction n φ x *
        (-pekarBarrierLaplacian
          (fun y => (positiveHalfSpaceModeRepresentative n y).re) x +
        (1 - (pekarUnitChoquardPotential x).re) *
          (positiveHalfSpaceModeRepresentative n x).re -
        (∫ y in positiveNormalHalfSpace n,
          positiveHalfSpaceModeKernel n x y *
            (positiveHalfSpaceModeRepresentative n y).re))) = 0 := by
  have hzero : (fun x : Spatial.EuclideanSpace3 =>
      positiveHalfSpaceGroundSquareFunction n φ x *
        (-pekarBarrierLaplacian
          (fun y => (positiveHalfSpaceModeRepresentative n y).re) x +
        (1 - (pekarUnitChoquardPotential x).re) *
          (positiveHalfSpaceModeRepresentative n x).re -
        (∫ y in positiveNormalHalfSpace n,
          positiveHalfSpaceModeKernel n x y *
            (positiveHalfSpaceModeRepresentative n y).re))) =ᵐ[
        volume.restrict (positiveNormalHalfSpace n)] (fun _ => 0) := by
    filter_upwards [ae_restrict_mem (isOpen_affinePositiveHalfSpace n 0).measurableSet]
      with x hx
    rw [positiveHalfSpaceMode_real_halfSpace_equation n hn x hx]
    ring
  rw [integral_congr_ae hzero]
  simp

end Spatial.Analysis
