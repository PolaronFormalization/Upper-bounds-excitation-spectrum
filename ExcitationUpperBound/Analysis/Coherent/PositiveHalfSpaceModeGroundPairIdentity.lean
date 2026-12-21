import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundNonlocalIntegrability
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundAlgebra

/-! The absolutely convergent reflected-kernel part of the compact
ground-state identity, with both Fubini orders justified. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

private lemma square_eq_mode_mul_ratio_sq
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n)
    (x : Spatial.EuclideanSpace3) (hx : x ∈ positiveNormalHalfSpace n) :
    positiveHalfSpaceGroundSquareFunction n φ x =
      (positiveHalfSpaceModeRepresentative n x).re *
        positiveHalfSpaceGroundRatioFunction n φ x ^ 2 := by
  have hp : (positiveHalfSpaceModeRepresentative n x).re ≠ 0 :=
    (positiveHalfSpaceModeRepresentative_pos n hx).ne'
  simp only [positiveHalfSpaceGroundSquareFunction,
    positiveHalfSpaceGroundRatioFunction, if_pos hx]
  field_simp [hp]

theorem positiveHalfSpaceGround_compact_pair_identity
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    (∫ x in positiveNormalHalfSpace n,
      ∫ y in positiveNormalHalfSpace n,
        positiveHalfSpaceModeKernel n x y *
          positiveHalfSpaceGroundSquareFunction n φ x *
            (positiveHalfSpaceModeRepresentative n y).re) -
      (∫ x in positiveNormalHalfSpace n,
        ∫ y in positiveNormalHalfSpace n,
          positiveHalfSpaceModeKernel n x y *
            (φ.val.val x).re * (φ.val.val y).re) =
      (1 / 2 : ℝ) *
        ∫ x in positiveNormalHalfSpace n,
          ∫ y in positiveNormalHalfSpace n,
            positiveHalfSpaceModeKernel n x y *
              (positiveHalfSpaceModeRepresentative n x).re *
              (positiveHalfSpaceModeRepresentative n y).re *
              (positiveHalfSpaceGroundRatioFunction n φ x -
                positiveHalfSpaceGroundRatioFunction n φ y) ^ 2 := by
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
    fun t => (1 / 2 : ℝ) * positiveHalfSpaceModeKernel n t.1 t.2 *
      p t.1 * p t.2 * (z t.1 - z t.2) ^ 2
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
  have hDpoint (t : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3)
      (ht : t ∈ H ×ˢ H) :
      D t = (1 / 2 : ℝ) * (A t + B t) - C t := by
    have hqx := square_eq_mode_mul_ratio_sq n φ t.1 ht.1
    have hqy := square_eq_mode_mul_ratio_sq n φ t.2 ht.2
    have hfx := positiveHalfSpaceGroundRatio_mul_mode n φ t.1 ht.1
    have hfy := positiveHalfSpaceGroundRatio_mul_mode n φ t.2 ht.2
    dsimp only [D, A, B, C, p, q, f, z]
    rw [hqx, hqy, ← hfx, ← hfy]
    ring
  have hiD : Integrable D (ν.prod ν) := by
    apply (((hiA.add hiB).const_mul (1 / 2 : ℝ)).sub hiC).congr
    rw [show ν.prod ν =
      ((volume : Measure Spatial.EuclideanSpace3).prod volume).restrict (H ×ˢ H)
      from Measure.prod_restrict H H]
    filter_upwards [ae_restrict_mem
      ((isOpen_affinePositiveHalfSpace n 0).measurableSet.prod
        (isOpen_affinePositiveHalfSpace n 0).measurableSet)] with t ht
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    exact (hDpoint t ht).symm
  have hAB : (∫ t, A t ∂(ν.prod ν)) = ∫ t, B t ∂(ν.prod ν) := by
    rw [integral_prod _ hiA, integral_prod _ hiB]
    exact positiveHalfSpaceGround_source_pair_symmetric n hn φ
  have hD : (∫ t, D t ∂(ν.prod ν)) =
      (∫ t, A t ∂(ν.prod ν)) - (∫ t, C t ∂(ν.prod ν)) := by
    have he : D =ᵐ[ν.prod ν] fun t => (1 / 2 : ℝ) * (A t + B t) - C t := by
      rw [show ν.prod ν =
        ((volume : Measure Spatial.EuclideanSpace3).prod volume).restrict (H ×ˢ H)
        from Measure.prod_restrict H H]
      filter_upwards [ae_restrict_mem
        ((isOpen_affinePositiveHalfSpace n 0).measurableSet.prod
          (isOpen_affinePositiveHalfSpace n 0).measurableSet)] with t ht
      exact hDpoint t ht
    rw [integral_congr_ae he]
    change (∫ t, (1 / 2 : ℝ) * (A + B) t - C t ∂(ν.prod ν)) = _
    rw [integral_sub ((hiA.add hiB).const_mul _) hiC,
      integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add hiA hiB, ← hAB]
    ring
  rw [integral_prod _ hiA, integral_prod _ hiC, integral_prod _ hiD] at hD
  dsimp only [A, C, D, p, f, q, z] at hD
  have hfactor :
      (∫ x, ∫ y,
        (1 / 2 : ℝ) * positiveHalfSpaceModeKernel n x y *
          (positiveHalfSpaceModeRepresentative n x).re *
          (positiveHalfSpaceModeRepresentative n y).re *
          (positiveHalfSpaceGroundRatioFunction n φ x -
            positiveHalfSpaceGroundRatioFunction n φ y) ^ 2 ∂ν ∂ν) =
        (1 / 2 : ℝ) * ∫ x, ∫ y,
          positiveHalfSpaceModeKernel n x y *
            (positiveHalfSpaceModeRepresentative n x).re *
            (positiveHalfSpaceModeRepresentative n y).re *
            (positiveHalfSpaceGroundRatioFunction n φ x -
              positiveHalfSpaceGroundRatioFunction n φ y) ^ 2 ∂ν ∂ν := by
    calc
      _ = ∫ x, ∫ y,
          (1 / 2 : ℝ) * (positiveHalfSpaceModeKernel n x y *
            (positiveHalfSpaceModeRepresentative n x).re *
            (positiveHalfSpaceModeRepresentative n y).re *
            (positiveHalfSpaceGroundRatioFunction n φ x -
              positiveHalfSpaceGroundRatioFunction n φ y) ^ 2) ∂ν ∂ν := by
          apply integral_congr_ae
          filter_upwards [] with x
          apply integral_congr_ae
          filter_upwards [] with y
          ring
      _ = _ := by simp only [integral_const_mul]
  rw [hfactor] at hD
  linarith

end Spatial.Analysis
