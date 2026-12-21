import ExcitationUpperBound.Pekar.Field.FieldDecay
noncomputable section
namespace Spatial.Analysis

/-- Every fixed ordinary derivative is bounded relative to the same original
positive field, by the native upper and lower polynomial tails. -/
theorem pekarField_word_relative_bound (w : List (Fin 3)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y,
      |coordinateWordDerivative w pekarFieldConvolutionRepresentative y| ≤
        K*pekarFieldConvolutionRepresentative y := by
  obtain ⟨c,hc,hlower⟩ := pekarFieldConvolutionRepresentative_positive_lower
  obtain ⟨C,hC,hupper⟩ := pekarFieldConvolutionRepresentative_word_decay w
  refine ⟨C/c,div_nonneg hC hc.le,?_⟩
  intro y
  have ht : 1 ≤ 1+‖y‖ := by linarith only [norm_nonneg y]
  have htpos : 0 < 1+‖y‖ := lt_of_lt_of_le zero_lt_one ht
  have hp : (1+‖y‖)^2 ≤ (1+‖y‖)^(2+w.length) := by
    rw [pow_add]
    exact le_mul_of_one_le_right (pow_nonneg htpos.le 2) (one_le_pow₀ ht)
  have hs : C/(1+‖y‖)^(2+w.length) ≤ C/(1+‖y‖)^2 :=
    div_le_div_of_nonneg_left hC (pow_pos htpos 2) hp
  calc
    _ ≤ C/(1+‖y‖)^2 := (hupper y).trans hs
    _ = (C/c)*(c/(1+‖y‖)^2) := by field_simp [ne_of_gt hc] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hlower y) (div_nonneg hC hc.le)

theorem pekarField_word_quotient_bounded (w : List (Fin 3)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y,
      |coordinateWordDerivative w pekarFieldConvolutionRepresentative y /
        pekarFieldConvolutionRepresentative y| ≤ K := by
  obtain ⟨K,hK,hb⟩ := pekarField_word_relative_bound w
  refine ⟨K,hK,?_⟩
  intro y
  rw [abs_div,abs_of_pos (pekarFieldConvolutionRepresentative_pos y)]
  exact (div_le_iff₀ (pekarFieldConvolutionRepresentative_pos y)).mpr (hb y)

end Spatial.Analysis
