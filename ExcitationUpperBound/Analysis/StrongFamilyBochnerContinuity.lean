import ExcitationUpperBound.Analysis.Coherent.CoherentElectronFrameContinuity
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
variable {P E F : Type*} [PseudoMetricSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Strong continuity and a local uniform bound lift the SAME bounded maps
to original electron Bochner L2. All bounds are discharged for native Weyl
maps in the application. -/
theorem continuous_electron_compLp_strong_family (T : P → E →L[ℂ] F)
    (hT : ∀ u : E, Continuous (fun p => T p u))
    (hB : ∀ p₀ : P, ∃ B : ℝ, 0 ≤ B ∧ ∀ p, dist p p₀ < 1 → ∀ u, ‖T p u‖ ≤ B * ‖u‖)
    (U : Lp E 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (fun p => (T p).compLpL 2 volume U) := by
  apply continuous_iff_continuousAt.mpr
  intro p₀
  obtain ⟨B, hBpos, hbound⟩ := hB p₀
  let A (p : P) := (T p).compLpL 2 volume U
  change Tendsto A (𝓝 p₀) (𝓝 (A p₀))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let f (p : P) (x : Spatial.EuclideanSpace3) : ℝ := ‖T p (U x) - T p₀ (U x)‖ ^ 2
  have hf (p) : AEStronglyMeasurable (f p) volume :=
    (((T p).continuous.comp_aestronglyMeasurable (Lp.memLp U).aestronglyMeasurable).sub
      ((T p₀).continuous.comp_aestronglyMeasurable (Lp.memLp U).aestronglyMeasurable)).norm.pow 2
  have hb : ∀ᶠ p in 𝓝 p₀, ∀ᵐ x ∂volume, ‖f p x‖ ≤ 4 * B ^ 2 * ‖U x‖ ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds p₀ (by norm_num : (0 : ℝ) < 1)] with p hp
    filter_upwards [] with x
    have h := (norm_sub_le (T p (U x)) (T p₀ (U x))).trans
      (add_le_add (hbound p hp (U x)) (hbound p₀ (by simp) (U x)))
    change ‖‖T p (U x) - T p₀ (U x)‖ ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsquare := pow_le_pow_left₀ (norm_nonneg (T p (U x) - T p₀ (U x))) h 2
    nlinarith only [hsquare]
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun p => f p x) (𝓝 p₀) (𝓝 (0 : ℝ)) := by
    filter_upwards [] with x
    have hc : Tendsto (fun _ : P => T p₀ (U x)) (𝓝 p₀) (𝓝 (T p₀ (U x))) := tendsto_const_nhds
    simpa only [f, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (((hT (U x)).tendsto p₀).sub hc).norm.pow 2
  have hint := tendsto_integral_filter_of_dominated_convergence (fun x => 4 * B ^ 2 * ‖U x‖ ^ 2)
    (Eventually.of_forall hf) hb
    (((memLp_two_iff_integrable_sq_norm (Lp.memLp U).aestronglyMeasurable).mp (Lp.memLp U)).const_mul _)
    hlim
  have he (p) : ‖A p - A p₀‖ ^ 2 = ∫ x, f p x ∂volume := by
    rw [l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (A p) (A p₀), (T p).coeFn_compLpL U,
      (T p₀).coeFn_compLpL U] with x hs hp h₀
    change (A p - A p₀) x = A p x - A p₀ x at hs
    change A p x = T p (U x) at hp
    change A p₀ x = T p₀ (U x) at h₀
    rw [hs, hp, h₀]
  have hs : Tendsto (fun p => ‖A p - A p₀‖ ^ 2) (𝓝 p₀) (𝓝 (0 : ℝ)) := by
    simpa only [he, integral_zero] using hint
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hs.sqrt

end Spatial.Analysis
