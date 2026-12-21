import ExcitationUpperBound.Fock.Weyl.BochnerWeylCutoffNumberGraphs
noncomputable section
open MeasureTheory
namespace Spatial.Bosons
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem bochnerWeylCutoff_second_moment (f : Spatial.Bosons.OneBoson) (N : ℕ)
    (U : BochnerFock μ Spatial.Bosons.Sector) :
    ‖amplify μ (cutoffWeylStrongNumberOutput f N) U‖ ^ 2 ≤
      (Real.sqrt (N + 1 : ℕ) + ‖f‖) ^ 2 *
        ‖amplify μ (cutoffWeylNumberRoot f (N + 1)) U‖ ^ 2 := by
  have h : ‖amplify μ (cutoffWeylStrongNumberOutput f N) U‖ ≤
      (Real.sqrt (N + 1 : ℕ) + ‖f‖) *
        ‖amplify μ (cutoffWeylNumberRoot f (N + 1)) U‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [amplify_ae μ (cutoffWeylStrongNumberOutput f N) U,
      amplify_ae μ (cutoffWeylNumberRoot f (N + 1)) U] with x hx hy
    rw [hx, hy]
    change ‖Spatial.Bosons.weylUnitary f (cutoffWeylNumberCompression f (N + 1) (U x))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    simpa only [mul_pow] using cutoffWeylNumberCompression_square_bound f (N + 1) (U x)
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
  simpa only [mul_pow] using hs

/-- Strong-domain and exact no-additive-constant moment bound on the ORIGINAL
    Bochner Fock space, for any electron/residual measure space. -/
theorem bochnerDisplacedNumberSecondMoment (C₀ α : ℝ) (hC : 0 < C₀) (ha : 1 ≤ α)
    (b : Spatial.Bosons.OneBoson) (U : BochnerFock μ Spatial.Bosons.Sector)
    (hU : amplify μ (cutoff Spatial.Bosons.Sector ⌊C₀ * α ^ 2⌋₊) U = U) :
    let W := amplify μ (Spatial.Bosons.weylUnitary ((α : ℂ) • b)).symm.toContinuousLinearEquiv.toContinuousLinearMap U
    ∃ V H : BochnerFock μ Spatial.Bosons.Sector,
      (W, V) ∈ (bochnerDiagonal μ Spatial.Bosons.Sector (fun n => (n : ℝ))).graph ∧
      (W, H) ∈ (bochnerNumberPower μ Spatial.Bosons.Sector (1 / 2)).graph ∧
      α⁻¹ ^ 4 * ‖V‖ ^ 2 ≤ displacedNumberMomentConstant C₀ b * α⁻¹ ^ 2 * ‖H‖ ^ 2 := by
  let f := -((α : ℂ) • b)
  let N := ⌊C₀ * α ^ 2⌋₊
  have hg := bochnerWeylCutoff_number_graphs μ f N U hU
  have he : (Spatial.Bosons.weylUnitary ((α : ℂ) • b)).symm.toContinuousLinearEquiv.toContinuousLinearMap =
      (Spatial.Bosons.weylUnitary f).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    exact Spatial.Bosons.weylUnitary_symm ((α : ℂ) • b) v
  refine ⟨amplify μ (cutoffWeylStrongNumberOutput f N) U,
    amplify μ (cutoffWeylNumberRoot f (N + 1)) U, ?_, ?_, ?_⟩
  · change (amplify μ (Spatial.Bosons.weylUnitary ((α : ℂ) • b)).symm.toContinuousLinearEquiv.toContinuousLinearMap U, _) ∈ _
    rw [he]
    exact hg.1
  · change (amplify μ (Spatial.Bosons.weylUnitary ((α : ℂ) • b)).symm.toContinuousLinearEquiv.toContinuousLinearMap U, _) ∈ _
    rw [he]
    exact hg.2
  · have hc := displacedNumberMomentConstant_bound C₀ α hC ha b N
      (Nat.floor_le (mul_nonneg hC.le (sq_nonneg α)))
    have hm := bochnerWeylCutoff_second_moment μ f N U
    have h₁ := mul_le_mul_of_nonneg_left hm (pow_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ α)) 4)
    have h₂ := mul_le_mul_of_nonneg_right hc
      (mul_nonneg (sq_nonneg α⁻¹) (sq_nonneg ‖amplify μ (cutoffWeylNumberRoot f (N + 1)) U‖))
    nlinarith only [h₁, h₂]

end Spatial.Bosons
