import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundPairIntegrability
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeKernelSymmetry

/-! Fubini symmetry for the actual mixed compact Euler-test/positive-mode
reflected-kernel pairing. Absolute integrability is supplied by the mixed
Coulomb density proof. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_source_pair_symmetric
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    (∫ x in positiveNormalHalfSpace n,
      ∫ y in positiveNormalHalfSpace n,
        positiveHalfSpaceModeKernel n x y *
          positiveHalfSpaceGroundSquareFunction n φ x *
            (positiveHalfSpaceModeRepresentative n y).re) =
      ∫ x in positiveNormalHalfSpace n,
        ∫ y in positiveNormalHalfSpace n,
          positiveHalfSpaceModeKernel n x y *
            (positiveHalfSpaceModeRepresentative n x).re *
              positiveHalfSpaceGroundSquareFunction n φ y := by
  let H := positiveNormalHalfSpace n
  let ν : Measure Spatial.EuclideanSpace3 := volume.restrict H
  let F : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → ℝ :=
    fun t => positiveHalfSpaceModeKernel n t.1 t.2 *
      positiveHalfSpaceGroundSquareFunction n φ t.1 *
        (positiveHalfSpaceModeRepresentative n t.2).re
  have hi : Integrable F (ν.prod ν) := by
    rw [show ν.prod ν =
      ((volume : Measure Spatial.EuclideanSpace3).prod volume).restrict (H ×ˢ H)
      from Measure.prod_restrict H H]
    exact positiveHalfSpaceGround_source_pair_integrable n hn φ
  change (∫ x, ∫ y, F (x, y) ∂ν ∂ν) =
    ∫ x, ∫ y,
      positiveHalfSpaceModeKernel n x y *
        (positiveHalfSpaceModeRepresentative n x).re *
          positiveHalfSpaceGroundSquareFunction n φ y ∂ν ∂ν
  calc
    _ = ∫ y, ∫ x, F (x, y) ∂ν ∂ν := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      apply integral_congr_ae
      filter_upwards [] with y
      dsimp only [F]
      rw [positiveHalfSpaceModeKernel_symmetric n y x]
      ring

end Spatial.Analysis
