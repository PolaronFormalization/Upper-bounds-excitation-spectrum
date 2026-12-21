import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundEqualityFatou

/-! Strict positivity of the reflected kernel and of the mode off the null
diagonal turns the zero Fatou integral into an almost everywhere equality
of the two limiting ratios. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_equality_ratio_pair_ae
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n)
    (hv : positiveHalfSpaceGround_realForm n hn v = 0) :
    ∃ F : Spatial.EuclideanSpace3 → ℂ,
      Measurable F ∧
      (F =ᵐ[((volume : Measure Spatial.EuclideanSpace3).restrict
        (positiveNormalHalfSpace n))]
        v.val.val (SobolevMultiIndex.zero 1)) ∧
      (∀ᵐ t ∂(((volume : Measure Spatial.EuclideanSpace3).restrict
        (positiveNormalHalfSpace n)).prod
        ((volume : Measure Spatial.EuclideanSpace3).restrict
          (positiveNormalHalfSpace n))),
        (F t.1).re / (positiveHalfSpaceModeRepresentative n t.1).re =
          (F t.2).re / (positiveHalfSpaceModeRepresentative n t.2).re) := by
  obtain ⟨F, hF, hFae, hzero⟩ :=
    positiveHalfSpaceGround_equality_limitKernel_zero_ae n hn v hv
  let H := positiveNormalHalfSpace n
  let ν : Measure Spatial.EuclideanSpace3 := volume.restrict H
  have hHm : MeasurableSet H := (isOpen_affinePositiveHalfSpace n 0).measurableSet
  have hHH : ∀ᵐ t ∂(ν.prod ν), t ∈ H ×ˢ H := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hHm.prod hHm)).mpr
    filter_upwards [ae_restrict_mem hHm] with x hx
    filter_upwards [ae_restrict_mem hHm] with y hy
    exact ⟨hx, hy⟩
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
  have hneH : ∀ᵐ t ∂(ν.prod ν), t.1 ≠ t.2 := by
    rw [show ν.prod ν =
      ((volume : Measure Spatial.EuclideanSpace3).prod volume).restrict (H ×ˢ H)
      from Measure.prod_restrict H H]
    exact ae_restrict_of_ae hne
  refine ⟨F, hF, hFae, ?_⟩
  filter_upwards [hzero, hHH, hneH] with t hz ht hxy
  have hp : 0 < (positiveHalfSpaceModeRepresentative n t.1).re :=
    positiveHalfSpaceModeRepresentative_pos n ht.1
  have hq : 0 < (positiveHalfSpaceModeRepresentative n t.2).re :=
    positiveHalfSpaceModeRepresentative_pos n ht.2
  have hK : 0 < positiveHalfSpaceModeKernel n t.1 t.2 :=
    positiveHalfSpaceModeKernel_pos n hn ht.1 ht.2 hxy
  have hc : 0 < positiveHalfSpaceModeKernel n t.1 t.2 *
      (positiveHalfSpaceModeRepresentative n t.1).re *
      (positiveHalfSpaceModeRepresentative n t.2).re :=
    mul_pos (mul_pos hK hp) hq
  have hD : 0 ≤ positiveHalfSpaceGroundLimitKernel n F t := by
    dsimp only [positiveHalfSpaceGroundLimitKernel]
    positivity
  have hD0 : positiveHalfSpaceGroundLimitKernel n F t = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp hz) hD
  change positiveHalfSpaceModeKernel n t.1 t.2 *
      (positiveHalfSpaceModeRepresentative n t.1).re *
      (positiveHalfSpaceModeRepresentative n t.2).re *
      ((F t.1).re / (positiveHalfSpaceModeRepresentative n t.1).re -
        (F t.2).re / (positiveHalfSpaceModeRepresentative n t.2).re) ^ 2 = 0 at hD0
  have hsq : ((F t.1).re / (positiveHalfSpaceModeRepresentative n t.1).re -
      (F t.2).re / (positiveHalfSpaceModeRepresentative n t.2).re) ^ 2 = 0 := by
    apply (mul_eq_zero.mp hD0).resolve_left hc.ne'
  nlinarith [sq_nonneg ((F t.1).re / (positiveHalfSpaceModeRepresentative n t.1).re -
    (F t.2).re / (positiveHalfSpaceModeRepresentative n t.2).re)]

end Spatial.Analysis
