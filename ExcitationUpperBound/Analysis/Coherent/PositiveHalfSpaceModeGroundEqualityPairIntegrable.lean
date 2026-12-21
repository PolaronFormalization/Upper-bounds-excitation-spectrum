import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundEqualityRepresentatives
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundPairIntegrability
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundNonlocalIntegrability

/-! The nonnegative ground-state difference kernel is absolutely integrable
on the actual half-space product for each compact trial. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_difference_pair_integrable
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    IntegrableOn (fun t : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      positiveHalfSpaceModeKernel n t.1 t.2 *
        (positiveHalfSpaceModeRepresentative n t.1).re *
        (positiveHalfSpaceModeRepresentative n t.2).re *
        (positiveHalfSpaceGroundRatioFunction n φ t.1 -
          positiveHalfSpaceGroundRatioFunction n φ t.2) ^ 2)
      (positiveNormalHalfSpace n ×ˢ positiveNormalHalfSpace n)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  let H := positiveNormalHalfSpace n
  let ν : Measure Spatial.EuclideanSpace3 := volume.restrict H
  let p : Spatial.EuclideanSpace3 → ℝ := fun x =>
    (positiveHalfSpaceModeRepresentative n x).re
  let f : Spatial.EuclideanSpace3 → ℝ := fun x => (φ.val.val x).re
  let q := positiveHalfSpaceGroundSquareFunction n φ
  let z := positiveHalfSpaceGroundRatioFunction n φ
  let A : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → ℝ :=
    fun t => positiveHalfSpaceModeKernel n t.1 t.2 * q t.1 * p t.2
  let B : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → ℝ :=
    fun t => positiveHalfSpaceModeKernel n t.1 t.2 * p t.1 * q t.2
  let C : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → ℝ :=
    fun t => positiveHalfSpaceModeKernel n t.1 t.2 * f t.1 * f t.2
  let D : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → ℝ :=
    fun t => positiveHalfSpaceModeKernel n t.1 t.2 * p t.1 * p t.2 *
      (z t.1 - z t.2) ^ 2
  have hiA : Integrable A (ν.prod ν) := by
    rw [show ν.prod ν =
      ((volume : Measure Spatial.EuclideanSpace3).prod volume).restrict (H ×ˢ H)
      from Measure.prod_restrict H H]
    exact positiveHalfSpaceGround_source_pair_integrable n hn φ
  have hiB : Integrable B (ν.prod ν) := by
    apply hiA.swap.congr
    filter_upwards [] with t
    dsimp only [Function.comp_apply, Prod.swap, A, B]
    rw [positiveHalfSpaceModeKernel_symmetric n t.2 t.1]
    ring
  have hiC : Integrable C (ν.prod ν) := by
    rw [show ν.prod ν =
      ((volume : Measure Spatial.EuclideanSpace3).prod volume).restrict (H ×ˢ H)
      from Measure.prod_restrict H H]
    exact positiveHalfSpaceGround_compact_nonlocal_integrable n hn φ
  have he (t : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3)
      (ht : t ∈ H ×ˢ H) : D t = A t + B t - 2 * C t := by
    have hpx : p t.1 ≠ 0 := (positiveHalfSpaceModeRepresentative_pos n ht.1).ne'
    have hpy : p t.2 ≠ 0 := (positiveHalfSpaceModeRepresentative_pos n ht.2).ne'
    have hqx : q t.1 = p t.1 * z t.1 ^ 2 := by
      dsimp only [q, p, z, positiveHalfSpaceGroundSquareFunction,
        positiveHalfSpaceGroundRatioFunction]
      rw [if_pos ht.1, if_pos ht.1]
      field_simp [hpx]
    have hqy : q t.2 = p t.2 * z t.2 ^ 2 := by
      dsimp only [q, p, z, positiveHalfSpaceGroundSquareFunction,
        positiveHalfSpaceGroundRatioFunction]
      rw [if_pos ht.2, if_pos ht.2]
      field_simp [hpy]
    have hfx : z t.1 * p t.1 = f t.1 :=
      positiveHalfSpaceGroundRatio_mul_mode n φ t.1 ht.1
    have hfy : z t.2 * p t.2 = f t.2 :=
      positiveHalfSpaceGroundRatio_mul_mode n φ t.2 ht.2
    dsimp only [D, A, B, C]
    rw [hqx, hqy, ← hfx, ← hfy]
    ring
  change Integrable D
    (((volume : Measure Spatial.EuclideanSpace3).prod volume).restrict (H ×ˢ H))
  rw [← Measure.prod_restrict]
  apply ((hiA.add hiB).sub (hiC.const_mul 2)).congr
  rw [show ν.prod ν =
    ((volume : Measure Spatial.EuclideanSpace3).prod volume).restrict (H ×ˢ H)
    from Measure.prod_restrict H H]
  filter_upwards [ae_restrict_mem
    ((isOpen_affinePositiveHalfSpace n 0).measurableSet.prod
      (isOpen_affinePositiveHalfSpace n 0).measurableSet)] with t ht
  dsimp only [Pi.add_apply, Pi.sub_apply]
  exact (he t ht).symm

end Spatial.Analysis
