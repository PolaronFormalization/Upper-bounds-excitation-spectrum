import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundCompactFinal
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundInside

/-! The compact ground-state identity for the actual normalized real L₊
form of the odd extension, with its exact factor of two. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_compact_realForm_identity
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    unitLinearizedRealForm
      (positiveHalfSpaceOddRealSobolev n φ)
      (positiveHalfSpaceOddRealSobolev n φ) =
      2 * ((∑ j : Fin 3, ∫ x in positiveNormalHalfSpace n,
        ((positiveHalfSpaceModeRepresentative n x).re) ^ 2 *
          (fderiv ℝ (positiveHalfSpaceGroundRatioFunction n φ) x
            (momentumAxis j)) ^ 2) +
      (1 / 2 : ℝ) *
        ∫ x in positiveNormalHalfSpace n,
          ∫ y in positiveNormalHalfSpace n,
            positiveHalfSpaceModeKernel n x y *
              (positiveHalfSpaceModeRepresentative n x).re *
              (positiveHalfSpaceModeRepresentative n y).re *
              (positiveHalfSpaceGroundRatioFunction n φ x -
                positiveHalfSpaceGroundRatioFunction n φ y) ^ 2) := by
  have hnorm := positiveHalfSpaceOddRealSobolev_halfSpace_norm_integrals n φ
  dsimp only at hnorm
  rcases hnorm with ⟨hmass, hgrad⟩
  have hm :
      ‖halfSpaceL2Restriction n
        ((SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ)).val
          (SobolevMultiIndex.zero 1))‖ ^ 2 =
      ∫ x in positiveNormalHalfSpace n, (φ.val.val x).re ^ 2 := by
    rw [hmass]
    apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
    intro x hx
    dsimp only
    rw [positiveHalfSpaceOddRealCore_eq_inside n hn φ hx]
  have hg :
      (∑ j : Fin 3,
        ‖halfSpaceL2Restriction n
          ((SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ)).val
            (sobolevFirstIndex j))‖ ^ 2) =
      ∑ j : Fin 3, ∫ x in positiveNormalHalfSpace n,
        (fderiv ℝ (fun y => (φ.val.val y).re) x (momentumAxis j)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hgrad j]
    apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
    intro x hx
    dsimp only
    rw [positiveHalfSpaceOddRealCore_directional_eq_inside n hn φ j hx]
  have hV :
      (∫ x in positiveNormalHalfSpace n,
        (pekarUnitChoquardPotential x).re *
          positiveHalfSpaceOddRealCore n φ x ^ 2) =
      ∫ x in positiveNormalHalfSpace n,
        (pekarUnitChoquardPotential x).re * (φ.val.val x).re ^ 2 := by
    apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
    intro x hx
    dsimp only
    rw [positiveHalfSpaceOddRealCore_eq_inside n hn φ hx]
  have hK :
      (∫ x in positiveNormalHalfSpace n,
        ∫ y in positiveNormalHalfSpace n,
          positiveHalfSpaceModeKernel n x y *
            positiveHalfSpaceOddRealCore n φ x *
              positiveHalfSpaceOddRealCore n φ y) =
      ∫ x in positiveNormalHalfSpace n,
        ∫ y in positiveNormalHalfSpace n,
          positiveHalfSpaceModeKernel n x y *
            (φ.val.val x).re * (φ.val.val y).re := by
    apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
    intro x hx
    dsimp only
    apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
    intro y hy
    dsimp only
    rw [positiveHalfSpaceOddRealCore_eq_inside n hn φ hx,
      positiveHalfSpaceOddRealCore_eq_inside n hn φ hy]
  rw [positiveHalfSpaceOddRealSobolev_form_eq_halfSpace n hn φ]
  rw [hm, hg, hV, hK]
  have he := positiveHalfSpaceGround_compact_integral_identity n hn φ
  linarith

end Spatial.Analysis
