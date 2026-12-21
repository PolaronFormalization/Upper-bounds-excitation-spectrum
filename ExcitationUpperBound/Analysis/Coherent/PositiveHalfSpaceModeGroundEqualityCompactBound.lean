import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundEqualityPairIntegrable
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundFormCompact

/-! The exact compact identity bounds the nonnegative weighted difference
kernel in the actual product measure by the full compact real form energy. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Spatial.Analysis

def positiveHalfSpaceGroundDifferenceKernel
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n)
    (t : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) : ℝ :=
  positiveHalfSpaceModeKernel n t.1 t.2 *
    (positiveHalfSpaceModeRepresentative n t.1).re *
    (positiveHalfSpaceModeRepresentative n t.2).re *
    (positiveHalfSpaceGroundRatioFunction n φ t.1 -
      positiveHalfSpaceGroundRatioFunction n φ t.2) ^ 2

theorem positiveHalfSpaceGround_differenceKernel_nonneg_ae
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    0 ≤ᵐ[((volume : Measure Spatial.EuclideanSpace3).restrict
      (positiveNormalHalfSpace n)).prod
      ((volume : Measure Spatial.EuclideanSpace3).restrict
        (positiveNormalHalfSpace n))]
      positiveHalfSpaceGroundDifferenceKernel n φ := by
  let H := positiveNormalHalfSpace n
  have hne : ∀ᵐ t : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3
      ∂((volume : Measure Spatial.EuclideanSpace3).prod volume), t.1 ≠ t.2 := by
    apply (Measure.ae_prod_iff_ae_ae (isClosed_diagonal.measurableSet.compl)).mpr
    apply Eventually.of_forall
    intro x
    filter_upwards [ae_pos_inverse_distance x] with y hy
    intro he
    have heq : x = y := by simpa using he
    rw [heq] at hy
    simp at hy
  rw [show ((volume : Measure Spatial.EuclideanSpace3).restrict H).prod
      ((volume : Measure Spatial.EuclideanSpace3).restrict H) =
      ((volume : Measure Spatial.EuclideanSpace3).prod volume).restrict (H ×ˢ H)
    from Measure.prod_restrict H H]
  filter_upwards [ae_restrict_mem
      ((isOpen_affinePositiveHalfSpace n 0).measurableSet.prod
        (isOpen_affinePositiveHalfSpace n 0).measurableSet),
    ae_restrict_of_ae hne] with t ht hxy
  have hk := (positiveHalfSpaceModeKernel_pos n hn ht.1 ht.2 hxy).le
  have hp := (positiveHalfSpaceModeRepresentative_pos n ht.1).le
  have hq := (positiveHalfSpaceModeRepresentative_pos n ht.2).le
  dsimp only [positiveHalfSpaceGroundDifferenceKernel]
  positivity

theorem positiveHalfSpaceGround_differenceKernel_integral_le_form
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    (∫ t, positiveHalfSpaceGroundDifferenceKernel n φ t
      ∂(((volume : Measure Spatial.EuclideanSpace3).restrict
        (positiveNormalHalfSpace n)).prod
        ((volume : Measure Spatial.EuclideanSpace3).restrict
          (positiveNormalHalfSpace n)))) ≤
      unitLinearizedRealForm (positiveHalfSpaceOddRealSobolev n φ)
        (positiveHalfSpaceOddRealSobolev n φ) := by
  let H := positiveNormalHalfSpace n
  let ν : Measure Spatial.EuclideanSpace3 := volume.restrict H
  have hi : Integrable (positiveHalfSpaceGroundDifferenceKernel n φ) (ν.prod ν) := by
    rw [show ν.prod ν =
      ((volume : Measure Spatial.EuclideanSpace3).prod volume).restrict (H ×ˢ H)
      from Measure.prod_restrict H H]
    exact positiveHalfSpaceGround_difference_pair_integrable n hn φ
  have he := positiveHalfSpaceGround_compact_realForm_identity n hn φ
  have hint : (∫ t, positiveHalfSpaceGroundDifferenceKernel n φ t ∂(ν.prod ν)) =
      ∫ x in H, ∫ y in H,
        positiveHalfSpaceGroundDifferenceKernel n φ (x, y) := by
    rw [integral_prod _ hi]
  rw [hint]
  dsimp only [positiveHalfSpaceGroundDifferenceKernel]
  have hg (j : Fin 3) : 0 ≤ ∫ x in H,
      ((positiveHalfSpaceModeRepresentative n x).re) ^ 2 *
        (fderiv ℝ (positiveHalfSpaceGroundRatioFunction n φ) x
          (momentumAxis j)) ^ 2 := by
    apply setIntegral_nonneg (isOpen_affinePositiveHalfSpace n 0).measurableSet
    intro x hx
    positivity
  have hsum : 0 ≤ ∑ j : Fin 3, ∫ x in H,
      ((positiveHalfSpaceModeRepresentative n x).re) ^ 2 *
        (fderiv ℝ (positiveHalfSpaceGroundRatioFunction n φ) x
          (momentumAxis j)) ^ 2 := Finset.sum_nonneg (fun j _ => hg j)
  linarith

theorem positiveHalfSpaceGround_differenceKernel_lintegral_le_form
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    (∫⁻ t, ENNReal.ofReal (positiveHalfSpaceGroundDifferenceKernel n φ t)
      ∂(((volume : Measure Spatial.EuclideanSpace3).restrict
        (positiveNormalHalfSpace n)).prod
        ((volume : Measure Spatial.EuclideanSpace3).restrict
          (positiveNormalHalfSpace n)))) ≤
      ENNReal.ofReal (unitLinearizedRealForm
        (positiveHalfSpaceOddRealSobolev n φ)
        (positiveHalfSpaceOddRealSobolev n φ)) := by
  let ν : Measure Spatial.EuclideanSpace3 :=
    volume.restrict (positiveNormalHalfSpace n)
  have hi : Integrable (positiveHalfSpaceGroundDifferenceKernel n φ) (ν.prod ν) := by
    rw [show ν.prod ν =
      ((volume : Measure Spatial.EuclideanSpace3).prod volume).restrict
        (positiveNormalHalfSpace n ×ˢ positiveNormalHalfSpace n)
      from Measure.prod_restrict (positiveNormalHalfSpace n) (positiveNormalHalfSpace n)]
    exact positiveHalfSpaceGround_difference_pair_integrable n hn φ
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (positiveHalfSpaceGround_differenceKernel_nonneg_ae n hn φ)]
  exact ENNReal.ofReal_le_ofReal
    (positiveHalfSpaceGround_differenceKernel_integral_le_form n hn φ)

end Spatial.Analysis
