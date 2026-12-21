import ExcitationUpperBound.Analysis.Translation.MomentumCubeProjection
import ExcitationUpperBound.Analysis.Translation.MomentumCubeCompleteness

/-! Exact AE representative of the blueprint's finite weighted-cell approximant. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators
open Classical
namespace Spatial.Analysis

def momentumCubeApproximationValue (Λ h : ℝ) (hΛ : 0 < Λ)
    (x y k : Spatial.EuclideanSpace3) : ℂ :=
  ∑ a : ↥(momentumCubeActive Λ h hΛ),
    physicalPhase (momentumCubeCorner h a.val +
      WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y) *
      physicalPhase k y * momentumCubeCellWeightValue Λ h a.val k

private lemma momentumCube_approximation_term_ae (Λ h : ℝ) (hΛ : 0 < Λ)
    (x y : Spatial.EuclideanSpace3) (a : ↥(momentumCubeActive Λ h hΛ)) :
    (((momentumCubeWeightNorm Λ h hΛ a.val : ℂ) *
      physicalPhase (momentumCubeCorner h a.val + WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y)) •
      momentumCubePhasedWeight Λ h hΛ y a.val : Spatial.OnePhonon)
      =ᵐ[(volume : Measure Spatial.EuclideanSpace3)] fun k =>
      physicalPhase (momentumCubeCorner h a.val + WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y) *
        physicalPhase k y * momentumCubeCellWeightValue Λ h a.val k := by
  have hn : momentumCubeWeightNorm Λ h hΛ a.val ≠ 0 := (Finset.mem_filter.mp a.property).2
  have hnc : (momentumCubeWeightNorm Λ h hΛ a.val : ℂ) ≠ 0 := by exact_mod_cast hn
  filter_upwards [Lp.coeFn_smul
    ((momentumCubeWeightNorm Λ h hΛ a.val : ℂ) *
      physicalPhase (momentumCubeCorner h a.val + WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y))
      (momentumCubePhasedWeight Λ h hΛ y a.val),
    momentumCubePhasedWeight_ae Λ h hΛ y a.val] with k hs hp
  rw [hs]
  change ((momentumCubeWeightNorm Λ h hΛ a.val : ℂ) *
    physicalPhase (momentumCubeCorner h a.val + WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y)) *
      momentumCubePhasedWeight Λ h hΛ y a.val k = _
  rw [hp]
  unfold momentumCubeCellWeightValue
  push_cast
  calc
    _ = ((momentumCubeWeightNorm Λ h hΛ a.val : ℂ) *
        (momentumCubeWeightNorm Λ h hΛ a.val : ℂ)⁻¹) *
      (physicalPhase (momentumCubeCorner h a.val + WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y) *
        physicalPhase k y * (momentumCubeCell h a.val).indicator
          (fun k => (SpatialInteraction.Model.cutoff 1 Λ k : ℂ)) k) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ hnc, one_mul]

/-- Cancelling each nonzero cell norm yields the literal finite phase sum. -/
theorem momentumCubeApproximation_ae (Λ h : ℝ) (hΛ : 0 < Λ)
    (x y : Spatial.EuclideanSpace3) :
    momentumCubeApproximation Λ h hΛ x y =ᵐ[(volume : Measure Spatial.EuclideanSpace3)]
      momentumCubeApproximationValue Λ h hΛ x y := by
  have hall : ∀ᵐ k : Spatial.EuclideanSpace3 ∂volume,
      ∀ a : ↥(momentumCubeActive Λ h hΛ),
      (((momentumCubeWeightNorm Λ h hΛ a.val : ℂ) *
        physicalPhase (momentumCubeCorner h a.val + WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y)) •
        momentumCubePhasedWeight Λ h hΛ y a.val : Spatial.OnePhonon) k =
      physicalPhase (momentumCubeCorner h a.val + WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y) *
        physicalPhase k y * momentumCubeCellWeightValue Λ h a.val k :=
    ae_all_iff.mpr (fun a => momentumCube_approximation_term_ae Λ h hΛ x y a)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun a : ↥(momentumCubeActive Λ h hΛ) =>
      ((momentumCubeWeightNorm Λ h hΛ a.val : ℂ) *
        physicalPhase (momentumCubeCorner h a.val + WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y)) •
        momentumCubePhasedWeight Λ h hΛ y a.val), hall] with k hs hk
  change (∑ a : ↥(momentumCubeActive Λ h hΛ),
    ((momentumCubeWeightNorm Λ h hΛ a.val : ℂ) *
      physicalPhase (momentumCubeCorner h a.val + WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y)) •
      momentumCubePhasedWeight Λ h hΛ y a.val : Spatial.OnePhonon) k = _
  rw [hs]
  exact Finset.sum_congr rfl (fun a _ => hk a)

end Spatial.Analysis
