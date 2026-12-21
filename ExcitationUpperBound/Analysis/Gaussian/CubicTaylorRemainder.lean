module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Spatial.Analysis

/-- A third-order remainder on a unit interval. This deliberately uses a
nonoptimal constant, obtained by three applications of the mean-value
inequality, and applies equally to real and Hilbert-valued functions. -/
theorem cubic_taylor_remainder_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f₀ f₁ f₂ f₃ : ℝ → E) (C : ℝ) (hC : 0 ≤ C)
    (h₀ : ∀ t, HasDerivAt f₀ (f₁ t) t)
    (h₁ : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (h₂ : ∀ t, HasDerivAt f₂ (f₃ t) t)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f₃ t‖ ≤ C) :
    ‖f₀ 1 - f₀ 0 - f₁ 0 - (1 / 2 : ℝ) • f₂ 0‖ ≤ C := by
  have htwo (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖f₂ t - f₂ 0‖ ≤ C := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s _ => (h₂ s).hasDerivWithinAt)
      (fun s hs => hbound s (Set.Ico_subset_Icc_self hs)) t ht
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left ht.2 hC)
  have hone (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖f₁ t - f₁ 0 - t • f₂ 0‖ ≤ C := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun s => f₁ s - s • f₂ 0) (f' := fun s => f₂ s - f₂ 0)
      (fun s _ => by simpa only [one_smul, id_eq] using
        ((h₁ s).fun_sub ((hasDerivAt_id s).smul_const (f₂ 0))).hasDerivWithinAt)
      (fun s hs => htwo s (Set.Ico_subset_Icc_self hs)) t ht
    have hb : C * (t - 0) ≤ C := by simpa using mul_le_mul_of_nonneg_left ht.2 hC
    simpa only [zero_smul, sub_zero, sub_right_comm] using h.trans hb
  have hquad (t : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
    convert ((hasDerivAt_id t).pow 2).div_const 2 using 1 <;> simp <;> ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s => f₀ s - s • f₁ 0 - (s ^ 2 / 2) • f₂ 0)
    (f' := fun s => f₁ s - f₁ 0 - s • f₂ 0)
    (fun s _ => by simpa only [one_smul, id_eq] using
      (((h₀ s).fun_sub ((hasDerivAt_id s).smul_const (f₁ 0))).fun_sub
        ((hquad s).smul_const (f₂ 0))).hasDerivWithinAt)
    (fun s hs => hone s (Set.Ico_subset_Icc_self hs))
  simpa only [one_smul, one_pow, zero_smul, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    zero_div, sub_zero, sub_right_comm] using h

end Spatial.Analysis
