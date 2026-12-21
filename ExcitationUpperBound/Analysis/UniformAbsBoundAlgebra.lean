import Mathlib.Analysis.Normed.Field.Basic
noncomputable section
namespace Spatial.Analysis
variable {α : Type*}

theorem exists_uniform_abs_bound_sub (f g : α → ℝ)
    (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C)
    (hg : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x| ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x-g x| ≤ C := by
  obtain ⟨A,hA,hAb⟩ := hf
  obtain ⟨B,hB,hBb⟩ := hg
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro x
  have hs : |f x-g x| ≤ |f x|+|g x| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le (f x) (g x)
  exact hs.trans (add_le_add (hAb x) (hBb x))

theorem exists_uniform_abs_bound_add (f g : α → ℝ)
    (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C)
    (hg : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x| ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x+g x| ≤ C := by
  obtain ⟨A,hA,hAb⟩ := hf
  obtain ⟨B,hB,hBb⟩ := hg
  exact ⟨A+B,add_nonneg hA hB,fun x => (abs_add_le _ _).trans (add_le_add (hAb x) (hBb x))⟩

theorem exists_uniform_abs_bound_mul (f g : α → ℝ)
    (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C)
    (hg : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x| ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x*g x| ≤ C := by
  obtain ⟨A,hA,hAb⟩ := hf
  obtain ⟨B,hB,hBb⟩ := hg
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro x
  rw [abs_mul]
  exact mul_le_mul (hAb x) (hBb x) (abs_nonneg _) hA

theorem exists_uniform_abs_bound_const (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : α, |c| ≤ C := ⟨|c|,abs_nonneg c,fun _ => le_rfl⟩

end Spatial.Analysis
