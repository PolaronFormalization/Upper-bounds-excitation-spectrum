import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundRealForm
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundFormCompact

/-! Positivity of the exact compact ground-state identity, with the singular
diagonal excluded only by its measure-zero representative. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_compact_realForm_nonneg
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    0 ≤ unitLinearizedRealForm
      (positiveHalfSpaceOddRealSobolev n φ)
      (positiveHalfSpaceOddRealSobolev n φ) := by
  have hs := (isOpen_affinePositiveHalfSpace n 0).measurableSet
  have hg (j : Fin 3) : 0 ≤ ∫ x in positiveNormalHalfSpace n,
      ((positiveHalfSpaceModeRepresentative n x).re) ^ 2 *
        (fderiv ℝ (positiveHalfSpaceGroundRatioFunction n φ) x
          (momentumAxis j)) ^ 2 := by
    apply setIntegral_nonneg hs
    intro x hx
    positivity
  have hk : 0 ≤ ∫ x in positiveNormalHalfSpace n,
      ∫ y in positiveNormalHalfSpace n,
        positiveHalfSpaceModeKernel n x y *
          (positiveHalfSpaceModeRepresentative n x).re *
          (positiveHalfSpaceModeRepresentative n y).re *
          (positiveHalfSpaceGroundRatioFunction n φ x -
            positiveHalfSpaceGroundRatioFunction n φ y) ^ 2 := by
    apply setIntegral_nonneg hs
    intro x hx
    apply setIntegral_nonneg_of_ae_restrict
    filter_upwards [ae_restrict_mem hs,
      ae_restrict_of_ae (ae_pos_inverse_distance x)] with y hy hd
    have hxy : x ≠ y := by
      intro he
      subst y
      simp at hd
    have hkernel := (positiveHalfSpaceModeKernel_pos n hn hx hy hxy).le
    have hpx := (positiveHalfSpaceModeRepresentative_pos n hx).le
    have hpy := (positiveHalfSpaceModeRepresentative_pos n hy).le
    positivity
  rw [positiveHalfSpaceGround_compact_realForm_identity n hn φ]
  have hsum : 0 ≤ ∑ j : Fin 3, ∫ x in positiveNormalHalfSpace n,
      ((positiveHalfSpaceModeRepresentative n x).re) ^ 2 *
        (fderiv ℝ (positiveHalfSpaceGroundRatioFunction n φ) x
          (momentumAxis j)) ^ 2 := Finset.sum_nonneg (fun j _ => hg j)
  linarith

end Spatial.Analysis
