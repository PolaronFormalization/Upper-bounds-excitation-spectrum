import ExcitationUpperBound.Analysis.Translation.MomentumCubeWeights
import StrongCoupling.Spatial.Analysis.Fourier
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! The blueprint's finite family of phased, normalized weighted cell vectors.
Zero-norm cells are omitted literally, and all vectors remain in original L². -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open Classical
namespace Spatial.Analysis

/-- Omit exactly the zero-norm cells from the finite retained family. -/
def momentumCubeActive (Λ h : ℝ) (hΛ : 0 < Λ) : Finset (Fin 3 → ℤ) :=
  (momentumCubeRetained Λ h).filter (fun a => momentumCubeWeightNorm Λ h hΛ a ≠ 0)

/-- The Fourier-side source vector e_C^y. -/
def momentumCubePhasedWeight (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (a : Fin 3 → ℤ) : Spatial.OnePhonon :=
  modulation y (momentumCubeUnitWeight Λ h hΛ a)

private lemma momentumCube_modulation_inner (y : Spatial.EuclideanSpace3)
    (f g : Spatial.OnePhonon) :
    ⟪modulation y f, modulation y g⟫_ℂ = ⟪f, g⟫_ℂ := by
  calc
    _ = ⟪physicalFourierUnitary (modulation y f),
        physicalFourierUnitary (modulation y g)⟫_ℂ :=
      (physicalFourierUnitary.inner_map_map (modulation y f) (modulation y g)).symm
    _ = ⟪translation (-y) (physicalFourierUnitary f),
        translation (-y) (physicalFourierUnitary g)⟫_ℂ := by
      rw [physicalFourier_modulation, physicalFourier_modulation]
    _ = ⟪physicalFourierUnitary f, physicalFourierUnitary g⟫_ℂ :=
      (translation (H := ℂ) (-y)).inner_map_map
        (physicalFourierUnitary f) (physicalFourierUnitary g)
    _ = ⟪f, g⟫_ℂ := physicalFourierUnitary.inner_map_map f g

lemma momentumCubePhasedWeight_ae (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (a : Fin 3 → ℤ) :
    momentumCubePhasedWeight Λ h hΛ y a =ᵐ[(volume : Measure Spatial.EuclideanSpace3)]
      fun k => physicalPhase k y *
        (((momentumCubeWeightNorm Λ h hΛ a)⁻¹ : ℝ) : ℂ) *
        (momentumCubeCell h a).indicator (fun k => (SpatialInteraction.Model.cutoff 1 Λ k : ℂ)) k := by
  filter_upwards [modulation_ae y (momentumCubeUnitWeight Λ h hΛ a),
    Lp.coeFn_smul ((momentumCubeWeightNorm Λ h hΛ a)⁻¹)
      (momentumCubeWeight Λ h hΛ a), momentumCubeWeight_ae Λ h hΛ a] with k hk hs hw
  change momentumCubePhasedWeight Λ h hΛ y a k = _
  change momentumCubePhasedWeight Λ h hΛ y a k =
    physicalPhase y k * momentumCubeUnitWeight Λ h hΛ a k at hk
  rw [hk]
  change (momentumCubeUnitWeight Λ h hΛ a) k =
    (momentumCubeWeightNorm Λ h hΛ a)⁻¹ • (momentumCubeWeight Λ h hΛ a) k at hs
  rw [hs, hw, physicalPhase_comm y k, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
  push_cast
  ac_rfl

/-- Disjoint weighted cells give exactly the finite orthonormal family used
for the concentration projection. -/
theorem momentumCubePhasedWeight_orthonormal (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (y : Spatial.EuclideanSpace3) :
    Orthonormal ℂ (fun a : ↥(momentumCubeActive Λ h hΛ) =>
      momentumCubePhasedWeight Λ h hΛ y a.val) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [momentumCubePhasedWeight, momentumCubePhasedWeight, momentumCube_modulation_inner]
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl, inner_self_eq_norm_sq_to_K,
      momentumCubeUnitWeight_norm Λ h hΛ a.val (Finset.mem_filter.mp a.property).2]
    norm_num
  · rw [if_neg hab]
    have hv : a.val ≠ b.val := fun he => hab (Subtype.ext he)
    rw [momentumCubeUnitWeight, momentumCubeUnitWeight,
      RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, inner_smul_right,
      momentumCubeWeight_inner_eq_zero Λ h hΛ hh a.val b.val hv]
    simp only [mul_zero]

lemma momentumCubeActive_card_le (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) :
    ((momentumCubeActive Λ h hΛ).card : ℝ) ≤ (2 * Λ / h + 3) ^ 3 := by
  have hc : (momentumCubeActive Λ h hΛ).card ≤ (momentumCubeRetained Λ h).card :=
    Finset.card_filter_le _ _
  calc
    _ ≤ ((momentumCubeRetained Λ h).card : ℝ) := by exact_mod_cast hc
    _ ≤ _ := momentumCubeRetained_card_le Λ h hΛ.le hh

end Spatial.Analysis
