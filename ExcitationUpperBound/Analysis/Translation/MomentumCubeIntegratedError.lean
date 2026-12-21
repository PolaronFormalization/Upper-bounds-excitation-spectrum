import ExcitationUpperBound.Analysis.Translation.MomentumCubePointwiseError

/-! Integrated squared approximation and projection error for the literal
physical cutoff packets, using the proved cell phase estimate. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- Fourier-side physical cutoff packet v-hat_(≤Λ,x). -/
def momentumCubeCutoffPacket (Λ : ℝ) (hΛ : 0 < Λ)
    (x : Spatial.EuclideanSpace3) : Spatial.OnePhonon :=
  modulation x (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ)

lemma momentumCubeCutoffPacket_ae (Λ : ℝ) (hΛ : 0 < Λ)
    (x : Spatial.EuclideanSpace3) :
    momentumCubeCutoffPacket Λ hΛ x =ᵐ[(volume : Measure Spatial.EuclideanSpace3)]
      fun k => physicalPhase k x * (SpatialInteraction.Model.cutoff 1 Λ k : ℂ) := by
  filter_upwards [modulation_ae x (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ),
    SpatialInteraction.Model.cutoffL2_ae 1 Λ (by norm_num) hΛ] with k hm hc
  change momentumCubeCutoffPacket Λ hΛ x k = _
  change momentumCubeCutoffPacket Λ hΛ x k =
    physicalPhase x k * SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ k at hm
  rw [hm, hc, physicalPhase_comm x k]

/-- The exact source squared-error estimate before the cutoff norm bound. -/
theorem momentumCubeApproximation_error_sq (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (x y : Spatial.EuclideanSpace3) :
    ‖momentumCubeCutoffPacket Λ hΛ x - momentumCubeApproximation Λ h hΛ x y‖ ^ 2 ≤
      (3 * h ^ 2 * ‖x - y‖ ^ 2) *
        ‖SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ‖ ^ 2 := by
  let f : Spatial.OnePhonon := momentumCubeCutoffPacket Λ hΛ x - momentumCubeApproximation Λ h hΛ x y
  let v : Spatial.OnePhonon := SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ
  let K : ℝ := 3 * h ^ 2 * ‖x - y‖ ^ 2
  have hpoint : ∀ᵐ k : Spatial.EuclideanSpace3 ∂volume, ‖f k‖ ^ 2 ≤ K * ‖v k‖ ^ 2 := by
    filter_upwards [Lp.coeFn_sub (momentumCubeCutoffPacket Λ hΛ x)
      (momentumCubeApproximation Λ h hΛ x y), momentumCubeCutoffPacket_ae Λ hΛ x,
      momentumCubeApproximation_ae Λ h hΛ x y,
      SpatialInteraction.Model.cutoffL2_ae 1 Λ (by norm_num) hΛ,
      momentumCubeApproximationValue_error_sq_ae Λ h hΛ hh x y] with k hs hf ha hv he
    change ‖(momentumCubeCutoffPacket Λ hΛ x - momentumCubeApproximation Λ h hΛ x y) k‖ ^ 2 ≤ _
    rw [hs]
    change ‖momentumCubeCutoffPacket Λ hΛ x k - momentumCubeApproximation Λ h hΛ x y k‖ ^ 2 ≤ _
    change ‖momentumCubeCutoffPacket Λ hΛ x k - momentumCubeApproximation Λ h hΛ x y k‖ ^ 2 ≤
      K * ‖SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ k‖ ^ 2
    rw [hf, ha, hv]
    exact he
  have hi := (Lp.memLp f).integrable_norm_pow (p := 2) (by norm_num)
  have hv := (Lp.memLp v).integrable_norm_pow (p := 2) (by norm_num)
  calc
    _ = ∫ k, ‖f k‖ ^ 2 := l2_norm_sq (𝕜 := ℂ) f
    _ ≤ ∫ k, K * ‖v k‖ ^ 2 := integral_mono_ae hi (hv.const_mul K) hpoint
    _ = K * ‖v‖ ^ 2 := by rw [integral_const_mul, ← l2_norm_sq (𝕜 := ℂ)]
    _ = _ := rfl

/-- Quantitative squared projection error, with the same cube mesh and rank. -/
theorem momentumCubeProjection_error_sq (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (x y : Spatial.EuclideanSpace3) :
    ‖momentumCubeCutoffPacket Λ hΛ x -
      momentumCubeProjection Λ h hΛ y (momentumCubeCutoffPacket Λ hΛ x)‖ ^ 2 ≤
      (21 * unitBallVolume) * h ^ 2 * ‖x - y‖ ^ 2 * Λ := by
  have hp := momentumCubeProjection_error_le_approximation Λ h hΛ x y (momentumCubeCutoffPacket Λ hΛ x)
  have hs := pow_le_pow_left₀
    (norm_nonneg (momentumCubeCutoffPacket Λ hΛ x -
      momentumCubeProjection Λ h hΛ y (momentumCubeCutoffPacket Λ hΛ x))) hp 2
  have hv := SpatialInteraction.Model.cutoffL2_norm_sq 1 Λ (by norm_num) hΛ
  have hK : 0 ≤ 3 * h ^ 2 * ‖x - y‖ ^ 2 := by positivity
  calc
    _ ≤ ‖momentumCubeCutoffPacket Λ hΛ x - momentumCubeApproximation Λ h hΛ x y‖ ^ 2 := hs
    _ ≤ (3 * h ^ 2 * ‖x - y‖ ^ 2) *
        ‖SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ‖ ^ 2 :=
      momentumCubeApproximation_error_sq Λ h hΛ hh x y
    _ ≤ (3 * h ^ 2 * ‖x - y‖ ^ 2) * (7 * unitBallVolume * 1 * Λ) :=
      mul_le_mul_of_nonneg_left hv hK
    _ = _ := by ring

end Spatial.Analysis
