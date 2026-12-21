import ExcitationUpperBound.Analysis.WeakHilbertMaps
import ExcitationUpperBound.Analysis.Riesz.HomogeneousSobolevCompletion
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! The Hilbert part of Pekar splitting on the original complex H¹ graph,
including the global norm bound derived from actual weak convergence. -/
noncomputable section
open Filter Set
open scoped Topology InnerProductSpace
namespace Spatial.Analysis

private lemma norm_sq_splitting_of_inner_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ℕ → H) (x : H)
    (hx : Tendsto (fun k => ⟪v k, x⟫_ℂ) atTop (𝓝 ⟪x, x⟫_ℂ)) :
    Tendsto (fun k => ‖v k‖ ^ 2 - ‖x‖ ^ 2 - ‖v k - x‖ ^ 2) atTop (𝓝 0) := by
  have hself : RCLike.re (⟪x, x⟫_ℂ) = ‖x‖ ^ 2 := by
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  have ht := (((Complex.continuous_re.tendsto _).comp hx).sub_const (‖x‖ ^ 2)).const_mul 2
  change Tendsto (fun k => 2 * (RCLike.re (⟪v k, x⟫_ℂ) - ‖x‖ ^ 2)) atTop
    (𝓝 (2 * (RCLike.re (⟪x, x⟫_ℂ) - ‖x‖ ^ 2))) at ht
  have he (k : ℕ) : ‖v k‖ ^ 2 - ‖x‖ ^ 2 - ‖v k - x‖ ^ 2 =
      2 * (RCLike.re (⟪v k, x⟫_ℂ) - ‖x‖ ^ 2) := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    ring
  simpa only [Function.comp_def, he, hself, sub_self, mul_zero] using ht

/-- Weak convergence in the source's explicit inner-product sense implies
uniform boundedness in the original H¹ norm. -/
theorem pekar_weak_sobolev_norm_bounded
    (v : ℕ → SobolevWeakSpace 1) (u : SobolevWeakSpace 1)
    (hw : ∀ y : SobolevWeakSpace 1,
      Tendsto (fun k => ⟪v k, y⟫_ℂ) atTop (𝓝 ⟪u, y⟫_ℂ)) :
    ∃ C : ℝ, ∀ k, ‖v k‖ ≤ C := by
  have hp : ∀ y : SobolevWeakSpace 1, ∃ C : ℝ,
      ∀ k, ‖innerSL ℂ (v k) y‖ ≤ C := by
    intro y
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hw y)).exists_norm_le
    exact ⟨C, fun k => hC _ (Set.mem_range_self k)⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun k => innerSL ℂ (v k)) hp
  exact ⟨C, fun k => by simpa only [innerSL_apply_norm] using hC k⟩

/-- The exact mass defect tends to zero for the actual remainder vₖ−u. -/
theorem pekar_weak_mass_splitting
    (v : ℕ → SobolevWeakSpace 1) (u : SobolevWeakSpace 1)
    (hw : ∀ y : SobolevWeakSpace 1,
      Tendsto (fun k => ⟪v k, y⟫_ℂ) atTop (𝓝 ⟪u, y⟫_ℂ)) :
    Tendsto (fun k => ‖(v k).val (SobolevMultiIndex.zero 1)‖ ^ 2 -
      ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 -
      ‖(v k - u).val (SobolevMultiIndex.zero 1)‖ ^ 2) atTop (𝓝 0) := by
  let L := sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)
  have h := norm_sq_splitting_of_inner_tendsto (fun k => L (v k)) (L u)
    (L.inner_tendsto_map hw (L u))
  change Tendsto (fun k => ‖L (v k)‖ ^ 2 - ‖L u‖ ^ 2 - ‖L (v k - u)‖ ^ 2)
    atTop (𝓝 0)
  simpa only [map_sub] using h

/-- The kinetic defect tends to zero for all three genuine weak derivatives,
using the actual Hilbert gradient map. -/
theorem pekar_weak_kinetic_splitting
    (v : ℕ → SobolevWeakSpace 1) (u : SobolevWeakSpace 1)
    (hw : ∀ y : SobolevWeakSpace 1,
      Tendsto (fun k => ⟪v k, y⟫_ℂ) atTop (𝓝 ⟪u, y⟫_ℂ)) :
    Tendsto (fun k => sobolevGradientNorm (v k) ^ 2 - sobolevGradientNorm u ^ 2 -
      sobolevGradientNorm (v k - u) ^ 2) atTop (𝓝 0) := by
  have h := norm_sq_splitting_of_inner_tendsto (fun k => sobolevGradientCLM (v k))
    (sobolevGradientCLM u) (sobolevGradientCLM.inner_tendsto_map hw (sobolevGradientCLM u))
  simpa only [← sobolevGradientCLM_norm, map_sub] using h

end Spatial.Analysis
