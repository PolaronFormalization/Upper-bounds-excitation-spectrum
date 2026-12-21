import ExcitationUpperBound.Analysis.Translation.MomentumCubeApproximationRepresentative

/-! Exact pointwise reduction to the unique momentum cell, with no rank factor. -/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
open Classical
namespace Spatial.Analysis

lemma momentumCubeApproximationValue_on_cell (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (x y k : Spatial.EuclideanSpace3) (a : ↥(momentumCubeActive Λ h hΛ))
    (hk : k ∈ momentumCubeCell h a.val) :
    momentumCubeApproximationValue Λ h hΛ x y k =
      physicalPhase (momentumCubeCenter h a.val) (x - y) * physicalPhase k y *
        (SpatialInteraction.Model.cutoff 1 Λ k : ℂ) := by
  unfold momentumCubeApproximationValue
  rw [Finset.sum_eq_single a]
  · rw [momentumCubeCellWeightValue, indicator_of_mem hk]
    rfl
  · intro b hb hba
    have hv : b.val ≠ a.val := fun he => hba (Subtype.ext he)
    have hkb : k ∉ momentumCubeCell h b.val := fun hmem =>
      Set.disjoint_left.mp (momentumCube_pairwise_disjoint h hh hv) hmem hk
    rw [momentumCubeCellWeightValue, indicator_of_notMem hkb]
    simp only [mul_zero]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

lemma momentumCubeApproximationValue_off_active_cell (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (x y k : Spatial.EuclideanSpace3) (a : Fin 3 → ℤ)
    (ha : a ∉ momentumCubeActive Λ h hΛ) (hk : k ∈ momentumCubeCell h a) :
    momentumCubeApproximationValue Λ h hΛ x y k = 0 := by
  apply Finset.sum_eq_zero
  intro b hb
  have hv : b.val ≠ a := fun he => ha (he ▸ b.property)
  have hkb : k ∉ momentumCubeCell h b.val := fun hmem =>
    Set.disjoint_left.mp (momentumCube_pairwise_disjoint h hh hv) hmem hk
  rw [momentumCubeCellWeightValue, indicator_of_notMem hkb]
  simp only [mul_zero]

/-- The exact squared phase error times the cutoff-square weight. -/
theorem momentumCubeApproximationValue_error_sq_ae (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (x y : Spatial.EuclideanSpace3) :
    ∀ᵐ k : Spatial.EuclideanSpace3 ∂volume,
      ‖physicalPhase k x * (SpatialInteraction.Model.cutoff 1 Λ k : ℂ) -
        momentumCubeApproximationValue Λ h hΛ x y k‖ ^ 2 ≤
      (3 * h ^ 2 * ‖x - y‖ ^ 2) * ‖(SpatialInteraction.Model.cutoff 1 Λ k : ℂ)‖ ^ 2 := by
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
  by_cases ha : a ∈ momentumCubeActive Λ h hΛ
  · rw [momentumCubeApproximationValue_on_cell Λ h hΛ hh x y k ⟨a, ha⟩ hka]
    have hp : physicalPhase k x = physicalPhase k (x - y) * physicalPhase k y := by
      rw [← physicalPhase_add_space, sub_add_cancel]
    have he : physicalPhase k x * (SpatialInteraction.Model.cutoff 1 Λ k : ℂ) -
        physicalPhase (momentumCubeCenter h a) (x - y) * physicalPhase k y *
          (SpatialInteraction.Model.cutoff 1 Λ k : ℂ) =
        (physicalPhase k (x - y) - physicalPhase (momentumCubeCenter h a) (x - y)) *
          physicalPhase k y * (SpatialInteraction.Model.cutoff 1 Λ k : ℂ) := by rw [hp]; ring
    rw [he, norm_mul, norm_mul, physicalPhase_norm, mul_one, mul_pow]
    exact mul_le_mul_of_nonneg_right (momentumCubeCell_phase_error_sq h hh a k x y hka) (sq_nonneg _)
  · have hz : (SpatialInteraction.Model.cutoff 1 Λ k : ℂ) = 0 := by
      have he := hk a ha
      simpa only [momentumCubeCellWeightValue, indicator_of_mem hka] using he
    rw [momentumCubeApproximationValue_off_active_cell Λ h hΛ hh x y k a ha hka, hz]
    simp only [mul_zero, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), le_refl]

end Spatial.Analysis
