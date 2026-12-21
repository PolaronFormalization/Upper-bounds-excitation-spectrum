import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfFormSourcePairing
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfFormNonlocal
import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelRealForm

/-! The actual normalized full-space real L₊ form of a compact odd core is
twice the literal reflected-kernel half-space form. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem positiveHalfSpaceOddRealSobolev_form_eq_halfSpace
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    unitLinearizedRealForm
      (positiveHalfSpaceOddRealSobolev n φ)
      (positiveHalfSpaceOddRealSobolev n φ) =
      2 * (‖halfSpaceL2Restriction n
          ((SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ)).val
            (SobolevMultiIndex.zero 1))‖ ^ 2 +
          (∑ j : Fin 3,
            ‖halfSpaceL2Restriction n
              ((SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ)).val
                (sobolevFirstIndex j))‖ ^ 2) -
          (∫ x in positiveNormalHalfSpace n,
            (pekarUnitChoquardPotential x).re *
              (positiveHalfSpaceOddRealCore n φ x) ^ 2) -
          (∫ x in positiveNormalHalfSpace n,
            ∫ y in positiveNormalHalfSpace n,
              positiveHalfSpaceModeKernel n x y *
                positiveHalfSpaceOddRealCore n φ x *
                positiveHalfSpaceOddRealCore n φ y)) := by
  let h := positiveHalfSpaceOddRealSobolev n φ
  let g := SobolevRealWeakSpace.toComplex h
  have hform : unitLinearizedRealForm h h =
      ‖g.val (SobolevMultiIndex.zero 1)‖ ^ 2 +
        (∑ j : Fin 3, ‖g.val (sobolevFirstIndex j)‖ ^ 2) -
        (⟪pekarUnitLinearizedSource g,
          g.val (SobolevMultiIndex.zero 1)⟫_ℂ).re := by
    unfold unitLinearizedRealForm unitLinearizedTestPairing
    rw [Complex.sub_re, Complex.add_re,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    change ((‖sobolevGradientCLM g‖ : ℂ) ^ 2).re +
      ((‖g.val (SobolevMultiIndex.zero 1)‖ : ℂ) ^ 2).re -
      (⟪pekarUnitLinearizedSource g,
        g.val (SobolevMultiIndex.zero 1)⟫_ℂ).re = _
    simp only [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [sobolevGradientCLM_apply]
    ring
  have hlocal := positiveHalfSpaceOddRealSobolev_local_form_split n hn φ
  dsimp only at hlocal
  have hsource := positiveHalfSpaceOddRealSobolev_source_pairing n φ
  have hnonlocal := positiveHalfSpaceOddCore_coulomb_pairing_eq_kernel n hn φ
  dsimp only
  linear_combination hform + hlocal - hsource - 2 * hnonlocal

end Spatial.Analysis
