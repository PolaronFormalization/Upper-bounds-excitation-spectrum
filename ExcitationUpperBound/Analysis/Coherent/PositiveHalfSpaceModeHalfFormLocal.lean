import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfFormKinetic
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfFormPotential

/-! Exact local mass, kinetic and potential contribution for the actual
real compact odd core, expressed in the original restricted L² coordinates. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem positiveHalfSpaceOddRealSobolev_local_form_split
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    let g := SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ)
    ‖g.val (SobolevMultiIndex.zero 1)‖ ^ 2 +
        (∑ j : Fin 3, ‖g.val (sobolevFirstIndex j)‖ ^ 2) -
        (∫ x, (pekarUnitChoquardPotential x).re *
          (positiveHalfSpaceOddRealCore n φ x) ^ 2) =
      2 * (‖halfSpaceL2Restriction n (g.val (SobolevMultiIndex.zero 1))‖ ^ 2 +
        (∑ j : Fin 3,
          ‖halfSpaceL2Restriction n (g.val (sobolevFirstIndex j))‖ ^ 2) -
        ∫ x in positiveNormalHalfSpace n,
          (pekarUnitChoquardPotential x).re *
            (positiveHalfSpaceOddRealCore n φ x) ^ 2) := by
  dsimp only
  let g := SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ)
  have ho := positiveHalfSpaceOddRealSobolev_odd n φ
  have hm := oddSobolev_mass_norm_sq_halfSpace n hn g ho
  have hg := oddSobolev_gradient_norm_sq_halfSpace n hn g ho
  have hv := positiveHalfSpaceOddCore_potential_split n hn φ
  simp_rw [mul_assoc] at hv
  rw [integral_const_mul] at hv
  linear_combination hm + hg - hv

end Spatial.Analysis
