import ExcitationUpperBound.Analysis.Potential.CoulombPotentialBound
import Mathlib.Analysis.Normed.Group.Bounded

/-! The explicit large-distance bound for compact densities and its C0 limit. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Spatial.Analysis

lemma norm_coulombPotential_le_of_support_bound (φ : CompactSchwartzTest)
    (R : ℝ) (hR : ∀ y ∈ tsupport φ.val, ‖y‖ ≤ R)
    (x : Spatial.EuclideanSpace3) (hx : R < ‖x‖) :
    ‖coulombPotential φ.val x‖ ≤ (‖x‖ - R)⁻¹ * (∫ y, ‖φ.val y‖) := by
  have hp : 0 < ‖x‖ - R := sub_pos.mpr hx
  have hb (y : Spatial.EuclideanSpace3) :
      ‖(‖x - y‖ : ℂ)⁻¹ * φ.val y‖ ≤ (‖x‖ - R)⁻¹ * ‖φ.val y‖ := by
    by_cases hz : φ.val y = 0
    · simp only [hz, mul_zero, norm_zero]
      exact le_refl 0
    have hy : ‖y‖ ≤ R := hR y (subset_tsupport φ.val hz)
    have hd : ‖x‖ - R ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hp hd) (norm_nonneg _)
  calc
    ‖coulombPotential φ.val x‖ ≤ ∫ y, ‖(‖x - y‖ : ℂ)⁻¹ * φ.val y‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y, (‖x‖ - R)⁻¹ * ‖φ.val y‖ :=
      integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
        (φ.val.integrable.norm.const_mul _) (Eventually.of_forall hb)
    _ = _ := integral_const_mul _ _

/-- The actual potential of a compact smooth density vanishes at infinity. -/
theorem coulombPotential_compactTest_tendsto_zero (φ : CompactSchwartzTest) :
    Tendsto (coulombPotential φ.val) (cocompact Spatial.EuclideanSpace3) (𝓝 0) := by
  obtain ⟨R, _, hR⟩ := φ.property.isBounded.exists_pos_norm_le
  have hn : Tendsto (fun x : Spatial.EuclideanSpace3 => ‖x‖)
      (cocompact Spatial.EuclideanSpace3) atTop := tendsto_norm_cocompact_atTop
  have hd : Tendsto (fun x : Spatial.EuclideanSpace3 => ‖x‖ - R)
      (cocompact Spatial.EuclideanSpace3) atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-R) hn
  have hi : Tendsto (fun x : Spatial.EuclideanSpace3 =>
      (‖x‖ - R)⁻¹ * (∫ y, ‖φ.val y‖)) (cocompact Spatial.EuclideanSpace3) (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (tendsto_inv_atTop_zero.comp hd).mul_const (∫ y, ‖φ.val y‖)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hi
  exact (hn.eventually (eventually_gt_atTop R)).mono
    (fun x hx => norm_coulombPotential_le_of_support_bound φ R hR x hx)

end Spatial.Analysis
