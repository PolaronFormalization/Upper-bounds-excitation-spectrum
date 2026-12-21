import ExcitationUpperBound.Analysis.Sobolev.SobolevLeibnizIndices

/-! The finite-box Pascal recurrence for the weak Sobolev Leibniz rule.
All coefficients act by natural scalar multiplication on an arbitrary additive target. -/
noncomputable section
open Finset
namespace Spatial.Analysis.SobolevMultiIndex

variable {m : ℕ} {V : Type*} [AddCommMonoid V]

/-- The coefficient index is incremented only inside its admitted box; `attach` supplies
that proof without introducing any additional multiindex carrier. -/
theorem sum_chooseCoeff_increment (β : SobolevMultiIndex m) (j : Fin 3)
    (horder : β.degree + 1 ≤ m) (H : SobolevMultiIndex m → SobolevMultiIndex m → V) :
    (∑ γ ∈ (β.increment j horder).lowerBox,
      (β.increment j horder).chooseCoeff γ • H γ ((β.increment j horder).subIndex γ)) =
    (∑ γ ∈ β.lowerBox, β.chooseCoeff γ •
      H γ ((β.subIndex γ).increment j (subIndex_increment_admissible β γ horder))) +
    (∑ γ ∈ β.lowerBox.attach, β.chooseCoeff γ.val •
      H (γ.val.increment j (increment_admissible γ.property horder)) (β.subIndex γ.val)) := by
  classical
  have hsubset : β.lowerBox ⊆ (β.increment j horder).lowerBox := by
    intro γ hγ
    apply (mem_lowerBox _ _).mpr
    intro i
    have hi := (mem_lowerBox β γ).mp hγ i
    simp only [increment_apply]
    omega
  have hfirst :
      (∑ γ ∈ (β.increment j horder).lowerBox,
        β.chooseCoeff γ • H γ ((β.increment j horder).subIndex γ)) =
      ∑ γ ∈ β.lowerBox, β.chooseCoeff γ •
        H γ ((β.subIndex γ).increment j (subIndex_increment_admissible β γ horder)) := by
    calc
      _ = ∑ γ ∈ β.lowerBox, β.chooseCoeff γ •
          H γ ((β.increment j horder).subIndex γ) := by
        apply Eq.symm
        apply Finset.sum_subset hsubset
        intro γ hγ hnot
        rw [chooseCoeff_eq_zero_of_not_mem hnot, zero_nsmul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro γ hγ
        rw [subIndex_increment_left hγ j horder]
  let S := (β.increment j horder).lowerBox.filter (fun γ => 0 < γ.val j)
  have hpositive :
      (∑ γ ∈ (β.increment j horder).lowerBox,
        (if 0 < γ.val j then β.chooseCoeff (γ.decrement j) else 0) •
          H γ ((β.increment j horder).subIndex γ)) =
      ∑ γ ∈ S, β.chooseCoeff (γ.decrement j) •
        H γ ((β.increment j horder).subIndex γ) := by
    dsimp only [S]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro γ hγ
    by_cases hpos : 0 < γ.val j <;> simp [hpos]
  have hsecond :
      (∑ γ ∈ S, β.chooseCoeff (γ.decrement j) •
        H γ ((β.increment j horder).subIndex γ)) =
      ∑ γ ∈ β.lowerBox.attach, β.chooseCoeff γ.val •
        H (γ.val.increment j (increment_admissible γ.property horder)) (β.subIndex γ.val) := by
    apply Eq.symm
    refine Finset.sum_bij
      (fun γ (_hγ : γ ∈ β.lowerBox.attach) =>
        γ.val.increment j (increment_admissible γ.property horder)) ?_ ?_ ?_ ?_
    · intro γ hγ
      apply Finset.mem_filter.mpr
      constructor
      · exact increment_mem_lowerBox γ.property j horder
      · simp [increment_apply]
    · intro γ₁ hγ₁ γ₂ hγ₂ heq
      apply Subtype.ext
      exact increment_injective j _ _ heq
    · intro δ hδ
      have hb : δ ∈ (β.increment j horder).lowerBox := (Finset.mem_filter.mp hδ).1
      have hp : 0 < δ.val j := (Finset.mem_filter.mp hδ).2
      have hd : δ.decrement j ∈ β.lowerBox := decrement_mem_lowerBox j horder hb hp
      refine ⟨⟨δ.decrement j, hd⟩, Finset.mem_attach _ _, ?_⟩
      exact increment_decrement δ j hp (increment_admissible hd horder)
    · intro γ hγ
      rw [decrement_increment, subIndex_increment_both]
  calc
    (∑ γ ∈ (β.increment j horder).lowerBox,
      (β.increment j horder).chooseCoeff γ • H γ ((β.increment j horder).subIndex γ)) =
        (∑ γ ∈ (β.increment j horder).lowerBox,
          β.chooseCoeff γ • H γ ((β.increment j horder).subIndex γ)) +
        (∑ γ ∈ (β.increment j horder).lowerBox,
          (if 0 < γ.val j then β.chooseCoeff (γ.decrement j) else 0) •
            H γ ((β.increment j horder).subIndex γ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro γ hγ
      rw [chooseCoeff_increment β γ j horder, add_nsmul]
    _ = _ := congrArg₂ (· + ·) hfirst (hpositive.trans hsecond)

end Spatial.Analysis.SobolevMultiIndex
