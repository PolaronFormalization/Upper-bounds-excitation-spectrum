import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundEqualityMeasurable

/-! Almost everywhere convergence of the literal positive weighted difference
kernel on the half-space product, with its measurable exceptional set explicit. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

def positiveHalfSpaceGroundLimitKernel
    (n : Spatial.EuclideanSpace3) (F : Spatial.EuclideanSpace3 → ℂ)
    (t : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) : ℝ :=
  positiveHalfSpaceModeKernel n t.1 t.2 *
    (positiveHalfSpaceModeRepresentative n t.1).re *
    (positiveHalfSpaceModeRepresentative n t.2).re *
    ((F t.1).re / (positiveHalfSpaceModeRepresentative n t.1).re -
      (F t.2).re / (positiveHalfSpaceModeRepresentative n t.2).re) ^ 2

theorem positiveHalfSpaceGround_differenceKernel_tendsto_ae_prod
    (n : Spatial.EuclideanSpace3)
    (φ : ℕ → HalfSpaceCompactTest n) (σ : ℕ → ℕ)
    (F : Spatial.EuclideanSpace3 → ℂ) (hF : Measurable F)
    (hφ : ∀ᵐ x ∂((volume : Measure Spatial.EuclideanSpace3).restrict
      (positiveNormalHalfSpace n)),
        Tendsto (fun k => (φ (σ k)).val.val x) atTop (𝓝 (F x))) :
    ∀ᵐ t ∂(((volume : Measure Spatial.EuclideanSpace3).restrict
      (positiveNormalHalfSpace n)).prod
      ((volume : Measure Spatial.EuclideanSpace3).restrict
        (positiveNormalHalfSpace n))),
      Tendsto (fun k => positiveHalfSpaceGroundDifferenceKernel n (φ (σ k)) t)
        atTop (𝓝 (positiveHalfSpaceGroundLimitKernel n F t)) := by
  let H := positiveNormalHalfSpace n
  let ν : Measure Spatial.EuclideanSpace3 := volume.restrict H
  let G : Set Spatial.EuclideanSpace3 :=
    {x | Tendsto (fun k => (φ (σ k)).val.val x) atTop (𝓝 (F x))}
  have hGm : MeasurableSet G :=
    measurableSet_tendsto_fun (fun k => (φ (σ k)).val.val.continuous.measurable) hF
  have hG : ∀ᵐ x ∂ν, x ∈ G := hφ
  have hGG : ∀ᵐ t ∂(ν.prod ν), t ∈ G ×ˢ G := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hGm.prod hGm)).mpr
    filter_upwards [hG] with x hx
    filter_upwards [hG] with y hy
    exact ⟨hx, hy⟩
  have hHm : MeasurableSet H := (isOpen_affinePositiveHalfSpace n 0).measurableSet
  have hHH : ∀ᵐ t ∂(ν.prod ν), t ∈ H ×ˢ H := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hHm.prod hHm)).mpr
    filter_upwards [ae_restrict_mem hHm] with x hx
    filter_upwards [ae_restrict_mem hHm] with y hy
    exact ⟨hx, hy⟩
  filter_upwards [hGG, hHH] with t ht hH
  have hc : Continuous (fun z : ℂ × ℂ =>
      positiveHalfSpaceModeKernel n t.1 t.2 *
        (positiveHalfSpaceModeRepresentative n t.1).re *
        (positiveHalfSpaceModeRepresentative n t.2).re *
        (z.1.re / (positiveHalfSpaceModeRepresentative n t.1).re -
          z.2.re / (positiveHalfSpaceModeRepresentative n t.2).re) ^ 2) := by
    fun_prop
  have hp := (hc.tendsto (F t.1, F t.2)).comp ((ht.1).prodMk_nhds ht.2)
  change Tendsto (fun k =>
      positiveHalfSpaceModeKernel n t.1 t.2 *
        (positiveHalfSpaceModeRepresentative n t.1).re *
        (positiveHalfSpaceModeRepresentative n t.2).re *
        (((φ (σ k)).val.val t.1).re /
          (positiveHalfSpaceModeRepresentative n t.1).re -
          ((φ (σ k)).val.val t.2).re /
            (positiveHalfSpaceModeRepresentative n t.2).re) ^ 2)
      atTop (𝓝 (positiveHalfSpaceGroundLimitKernel n F t)) at hp
  have hx : t.1 ∈ positiveNormalHalfSpace n := hH.1
  have hy : t.2 ∈ positiveNormalHalfSpace n := hH.2
  simpa only [positiveHalfSpaceGroundDifferenceKernel,
    positiveHalfSpaceGroundLimitKernel, positiveHalfSpaceGroundRatioFunction,
    if_pos hx, if_pos hy, Function.comp_apply] using hp

end Spatial.Analysis
