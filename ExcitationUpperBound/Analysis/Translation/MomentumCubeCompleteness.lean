import ExcitationUpperBound.Analysis.Translation.MomentumCubeOrthonormal
import ExcitationUpperBound.Analysis.Translation.MomentumCubePartition

/-! Omitted weighted cells vanish almost everywhere; the retained nonzero
cells therefore recover the actual cutoff without an assumed covering packet. -/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
open Classical
namespace Spatial.Analysis

def momentumCubeCellWeightValue (Λ h : ℝ) (a : Fin 3 → ℤ)
    (k : Spatial.EuclideanSpace3) : ℂ :=
  (momentumCubeCell h a).indicator (fun k => (SpatialInteraction.Model.cutoff 1 Λ k : ℂ)) k

lemma momentumCube_omitted_weight_ae_zero (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (a : Fin 3 → ℤ) (ha : a ∉ momentumCubeActive Λ h hΛ) :
    momentumCubeCellWeightValue Λ h a =ᵐ[(volume : Measure Spatial.EuclideanSpace3)] 0 := by
  by_cases hr : a ∈ momentumCubeRetained Λ h
  · have hn : momentumCubeWeightNorm Λ h hΛ a = 0 := by
      by_contra hn
      exact ha (Finset.mem_filter.mpr ⟨hr, hn⟩)
    have hz : momentumCubeWeight Λ h hΛ a = 0 := norm_eq_zero.mp hn
    filter_upwards [momentumCubeWeight_ae Λ h hΛ a,
      Lp.coeFn_zero ℂ 2 (volume : Measure Spatial.EuclideanSpace3)] with k hk hzero
    change momentumCubeCellWeightValue Λ h a k = (0 : ℂ)
    change momentumCubeWeight Λ h hΛ a k = momentumCubeCellWeightValue Λ h a k at hk
    rw [hz] at hk
    exact hk.symm.trans hzero
  · have hm : (volume : Measure Spatial.EuclideanSpace3)
        (momentumCubeCell h a ∩ Metric.closedBall 0 Λ) = 0 := by
      apply le_antisymm _ zero_le
      exact not_lt.mp (fun hp => hr ((momentumCube_mem_retained_iff Λ h hh a).2 hp))
    have hav : ∀ᵐ k : Spatial.EuclideanSpace3 ∂volume,
        k ∉ momentumCubeCell h a ∩ Metric.closedBall 0 Λ := by
      rw [ae_iff]
      simp only [not_not]
      change (volume : Measure Spatial.EuclideanSpace3)
        (momentumCubeCell h a ∩ Metric.closedBall 0 Λ) = 0
      exact hm
    filter_upwards [hav] with k hk
    change momentumCubeCellWeightValue Λ h a k = (0 : ℂ)
    unfold momentumCubeCellWeightValue
    by_cases hc : k ∈ momentumCubeCell h a
    · have hb : ¬‖k‖ ≤ Λ := by
        intro hb
        exact hk ⟨hc, by simpa only [Metric.mem_closedBall, dist_zero_right] using hb⟩
      simp only [indicator_of_mem hc, SpatialInteraction.Model.cutoff, if_neg hb, Complex.ofReal_zero]
    · exact indicator_of_notMem hc _

/-- The source's finite weighted-cell decomposition of the cutoff, including
all zero-volume and zero-norm omissions. -/
theorem momentumCube_cutoff_eq_sum_cells_ae (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) :
    (fun k => ∑ a ∈ momentumCubeActive Λ h hΛ, momentumCubeCellWeightValue Λ h a k)
      =ᵐ[(volume : Measure Spatial.EuclideanSpace3)]
        (fun k => (SpatialInteraction.Model.cutoff 1 Λ k : ℂ)) := by
  have hall : ∀ᵐ k : Spatial.EuclideanSpace3 ∂volume,
      ∀ a : Fin 3 → ℤ, a ∉ momentumCubeActive Λ h hΛ → momentumCubeCellWeightValue Λ h a k = 0 := by
    apply ae_all_iff.mpr
    intro a
    by_cases ha : a ∈ momentumCubeActive Λ h hΛ
    · exact Eventually.of_forall (fun _ hn => False.elim (hn ha))
    · exact (momentumCube_omitted_weight_ae_zero Λ h hΛ hh a ha).mono (fun _ hk _ => hk)
  filter_upwards [hall] with k hk
  let a : Fin 3 → ℤ := fun j => ⌊k j / h⌋
  have hka : k ∈ momentumCubeCell h a := momentumCubeCell_floor h hh k
  have hz (b : Fin 3 → ℤ) (hba : b ≠ a) : momentumCubeCellWeightValue Λ h b k = 0 := by
    apply indicator_of_notMem
    intro hkb
    exact Set.disjoint_left.mp (momentumCube_pairwise_disjoint h hh hba) hkb hka
  have he : momentumCubeCellWeightValue Λ h a k = (SpatialInteraction.Model.cutoff 1 Λ k : ℂ) :=
    indicator_of_mem hka _
  by_cases ha : a ∈ momentumCubeActive Λ h hΛ
  · rw [Finset.sum_eq_single a]
    · exact he
    · intro b hb hba
      exact hz b hba
    · exact fun hn => False.elim (hn ha)
  · have hs : (∑ b ∈ momentumCubeActive Λ h hΛ, momentumCubeCellWeightValue Λ h b k) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      exact hz b (fun heq => ha (heq ▸ hb))
    rw [hs, ← he]
    exact (hk a ha).symm

end Spatial.Analysis
