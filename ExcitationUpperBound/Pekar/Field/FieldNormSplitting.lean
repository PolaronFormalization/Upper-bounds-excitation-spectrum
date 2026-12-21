import ExcitationUpperBound.Pekar.Functional.Functional
import Mathlib.Analysis.InnerProductSpace.Basic

/-! The Hilbert square expansion needed for the nonlocal Pekar splitting.
The perturbation is the actual cross-density field in the application. -/
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis

/-- A bounded remainder field, weakly orthogonal to the fixed field, and a
strongly vanishing density error give the exact interaction square splitting. -/
theorem pekar_field_norm_splitting (x : Spatial.OnePhonon)
    (r e : ℕ → Spatial.OnePhonon) (C : ℝ)
    (hr : ∀ n, ‖r n‖ ≤ C)
    (hw : Tendsto (fun n => ⟪x, r n⟫_ℂ) atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ‖x + r n + e n‖ ^ 2 - ‖x‖ ^ 2 - ‖r n‖ ^ 2)
      atTop (𝓝 0) := by
  have hen : Tendsto (fun n => ‖e n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using he.norm
  have hb (n : ℕ) : ‖x + r n‖ ≤ ‖x‖ + C :=
    (norm_add_le _ _).trans (add_le_add le_rfl (hr n))
  have hip : Tendsto (fun n => ‖⟪x + r n, e n⟫_ℂ‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      (norm_inner_le_norm (x + r n) (e n)).trans
        (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _)))
    simpa only [mul_zero] using hen.const_mul (‖x‖ + C)
  have hi : Tendsto (fun n => ⟪x + r n, e n⟫_ℂ) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using hip)
  have hwr := (Complex.continuous_re.tendsto _).comp hw
  have hir := (Complex.continuous_re.tendsto _).comp hi
  change Tendsto (fun n => RCLike.re (⟪x, r n⟫_ℂ)) atTop (𝓝 0) at hwr
  change Tendsto (fun n => RCLike.re (⟪x + r n, e n⟫_ℂ)) atTop (𝓝 0) at hir
  have ht := ((hwr.const_mul 2).add (hir.const_mul 2)).add (hen.pow 2)
  have hid (n : ℕ) : ‖x + r n + e n‖ ^ 2 - ‖x‖ ^ 2 - ‖r n‖ ^ 2 =
      2 * RCLike.re (⟪x, r n⟫_ℂ) +
        2 * RCLike.re (⟪x + r n, e n⟫_ℂ) + ‖e n‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ) (x + r n) (e n), norm_add_sq (𝕜 := ℂ) x (r n)]
    ring
  simpa only [Function.comp_def, Complex.zero_re, mul_zero, add_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), hid] using ht

end Spatial.Analysis
