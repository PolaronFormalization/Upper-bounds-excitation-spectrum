import ExcitationUpperBound.Analysis.Translation.MomentumCubeStrongContinuity

/-! Full weighted momentum-cube approximation endpoint, with the literal
finite-cell construction, physical Fourier convention and translation action. -/
noncomputable section
namespace Spatial.Analysis

def momentumCubeApproximationConstant : ℝ := 125 + momentumCubeErrorConstant

lemma momentumCubeApproximationConstant_pos : 0 < momentumCubeApproximationConstant := by
  unfold momentumCubeApproximationConstant
  linarith [momentumCubeErrorConstant_nonneg]

lemma momentumCubePhysicalProjection_rank_uniform (Λ h : ℝ) (hΛ : 0 < Λ)
    (hh : 0 < h) (hle : h ≤ Λ) (y : Spatial.EuclideanSpace3) :
    (Module.finrank ℂ (momentumCubePhysicalProjection Λ h hΛ y).range : ℝ) ≤
      momentumCubeApproximationConstant * (Λ / h) ^ 3 := by
  have hratio : 1 ≤ Λ / h := (le_div_iff₀ hh).2 (by simpa using hle)
  have hb : 2 * Λ / h + 3 ≤ 5 * (Λ / h) := by
    rw [show 2 * Λ / h = 2 * (Λ / h) by ring]
    linarith
  have hn : 0 ≤ 2 * Λ / h + 3 := by positivity
  have hp := pow_le_pow_left₀ hn hb 3
  calc
    _ ≤ (2 * Λ / h + 3) ^ 3 := momentumCubePhysicalProjection_rank_le Λ h hΛ hh y
    _ ≤ (5 * (Λ / h)) ^ 3 := hp
    _ = 125 * (Λ / h) ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by unfold momentumCubeApproximationConstant; linarith [momentumCubeErrorConstant_nonneg])
      (pow_nonneg (div_nonneg hΛ.le hh.le) _)

lemma momentumCubePhysicalProjection_error_uniform (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (x y : Spatial.EuclideanSpace3) :
    ‖momentumCubePhysicalPacket Λ hΛ x -
      momentumCubePhysicalProjection Λ h hΛ y (momentumCubePhysicalPacket Λ hΛ x)‖ ≤
      momentumCubeApproximationConstant * h * ‖x - y‖ * Real.sqrt Λ := by
  calc
    _ ≤ momentumCubeErrorConstant * h * ‖x - y‖ * Real.sqrt Λ :=
      momentumCubePhysicalProjection_error_le Λ h hΛ hh x y
    _ ≤ _ := by
      have hc : momentumCubeErrorConstant ≤ momentumCubeApproximationConstant := by
        unfold momentumCubeApproximationConstant
        linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hh.le) (norm_nonneg _))
        (Real.sqrt_nonneg _)

/-- Blueprint weighted momentum cubes, including orthogonal projection,
finite rank, exact phase-conjugation and strong continuity. The positive
cutoff proof is derived from Λ≥1, so no extra cutoff assumption is used. -/
theorem exists_momentumCubeApproximation_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (Λ h : ℝ) (hΛone : 1 ≤ Λ) (hh : 0 < h), h ≤ Λ →
      let hΛ : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛone
      (∀ y : Spatial.EuclideanSpace3,
        FiniteDimensional ℂ (momentumCubePhysicalSpan Λ h hΛ y) ∧
        momentumCubePhysicalProjection Λ h hΛ y = (momentumCubePhysicalSpan Λ h hΛ y).starProjection ∧
        (Module.finrank ℂ (momentumCubePhysicalProjection Λ h hΛ y).range : ℝ) ≤ C * (Λ / h) ^ 3) ∧
      (∀ x y : Spatial.EuclideanSpace3,
        ‖momentumCubePhysicalPacket Λ hΛ x -
          momentumCubePhysicalProjection Λ h hΛ y (momentumCubePhysicalPacket Λ hΛ x)‖ ≤
          C * h * ‖x - y‖ * Real.sqrt Λ) ∧
      (∀ (y : Spatial.EuclideanSpace3) (f : Spatial.OnePhonon),
        momentumCubePhysicalProjection Λ h hΛ y f =
          lpTranslation 2 y (momentumCubePhysicalProjection Λ h hΛ 0 (lpTranslation 2 (-y) f))) ∧
      (∀ f : Spatial.OnePhonon, Continuous (fun y : Spatial.EuclideanSpace3 =>
        momentumCubePhysicalProjection Λ h hΛ y f)) := by
  refine ⟨momentumCubeApproximationConstant, momentumCubeApproximationConstant_pos, ?_⟩
  intro Λ h hΛone hh hle
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    exact ⟨inferInstance, momentumCubePhysicalProjection_eq_starProjection Λ h _ y,
      momentumCubePhysicalProjection_rank_uniform Λ h _ hh hle y⟩
  · exact fun x y => momentumCubePhysicalProjection_error_uniform Λ h _ hh x y
  · exact fun y f => momentumCubePhysicalProjection_translation Λ h _ y f
  · exact fun f => continuous_momentumCubePhysicalProjection Λ h _ f

end Spatial.Analysis
