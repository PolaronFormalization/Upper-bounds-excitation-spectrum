import ExcitationUpperBound.Analysis.LocalizedFieldSandwich
import ExcitationUpperBound.Analysis.Gaussian.GaussianLocalization

/-! The compact overlap envelope has finite weighted moments with precisely
the spatial radius power `3+j`. Combined with Gaussian localization this
keeps the projection volume factor explicit. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem cutoffOverlapEnvelope_moment_indicator (R : ℝ) (j : ℕ) :
    (fun y : Spatial.EuclideanSpace3 => ‖y‖^j * cutoffOverlapEnvelope R y) =
      (Metric.closedBall 0 (4*R)).indicator (fun y => ‖y‖^j) := by
  funext y
  by_cases hy : y ∈ Metric.closedBall 0 (4*R)
  · simp [cutoffOverlapEnvelope, hy]
  · simp [cutoffOverlapEnvelope, hy]

theorem cutoffOverlapEnvelope_moment_integrable (R : ℝ) (j : ℕ) :
    Integrable (fun y : Spatial.EuclideanSpace3 => ‖y‖^j * cutoffOverlapEnvelope R y) := by
  rw [cutoffOverlapEnvelope_moment_indicator]
  exact ((continuous_norm.pow j).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : Spatial.EuclideanSpace3) (4*R))).integrable_indicator
      Metric.isClosed_closedBall.measurableSet

theorem cutoffOverlapEnvelope_integral (R : ℝ) (hR : 0 < R) :
    (∫ y : Spatial.EuclideanSpace3, cutoffOverlapEnvelope R y) =
      unitBallVolume * (4*R)^3 := by
  unfold cutoffOverlapEnvelope
  rw [integral_indicator_const 1 Metric.isClosed_closedBall.measurableSet,
    smul_eq_mul, mul_one]
  change ((volume : Measure Spatial.EuclideanSpace3) (Metric.closedBall 0 (4*R))).toReal = _
  rw [spaceClosedBallVolume (4*R) (by positivity), ENNReal.toReal_ofReal
    (mul_nonneg unitBallVolume_pos.le (pow_nonneg (by positivity) _))]

theorem cutoffOverlapEnvelope_moment_bound (R : ℝ) (hR : 0 < R) (j : ℕ) :
    (∫ y : Spatial.EuclideanSpace3, ‖y‖^j * cutoffOverlapEnvelope R y) ≤
      (unitBallVolume * 4^(3+j)) * R^(3+j) := by
  have henv : Integrable (cutoffOverlapEnvelope R) := by
    simpa only [pow_zero, one_mul] using cutoffOverlapEnvelope_moment_integrable R 0
  have hbnd : ∀ y : Spatial.EuclideanSpace3,
      ‖y‖^j * cutoffOverlapEnvelope R y ≤ (4*R)^j * cutoffOverlapEnvelope R y := by
    intro y
    by_cases hy : y ∈ Metric.closedBall 0 (4*R)
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg y)
        (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy) j)
          (cutoffOverlapEnvelope_nonneg R y)
    · simp only [cutoffOverlapEnvelope, Set.indicator_of_notMem hy, mul_zero, le_refl]
  calc
    _ ≤ ∫ y : Spatial.EuclideanSpace3, (4*R)^j * cutoffOverlapEnvelope R y :=
      integral_mono_ae (cutoffOverlapEnvelope_moment_integrable R j)
        (henv.const_mul _) (Filter.Eventually.of_forall hbnd)
    _ = (4*R)^j * (unitBallVolume * (4*R)^3) := by
      rw [integral_const_mul, cutoffOverlapEnvelope_integral R hR]
    _ = _ := by rw [pow_add, mul_pow, mul_pow]; ring

set_option maxHeartbeats 1000000 in
/-- A localized Bochner integral retains the exact inverse Gaussian power;
only its exponentially small exterior term sees the overlap volume. -/
theorem cutoffOverlap_gaussian_integral_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Spatial.EuclideanSpace3 → E) (hf : AEStronglyMeasurable f)
    (B : Spatial.EuclideanSpace3 → ℝ) (j : ℕ) {c s R C : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hR : 0 < R) (hC : 0 ≤ C)
    (hsep : ∀ y, c * min (‖y‖^2) 1 ≤ B y)
    (hbound : ∀ᵐ y : Spatial.EuclideanSpace3,
      ‖f y‖ ≤ ‖y‖^j * (C * cutoffOverlapEnvelope R y) * Real.exp (-(s^2 * B y))) :
    Integrable f ∧ ‖∫ y : Spatial.EuclideanSpace3, f y‖ ≤
      C * (s^(3+j))⁻¹ * Spatial.gaussianMoment (V := Spatial.EuclideanSpace3) j c +
        Real.exp (-c*s^2) * C * ((unitBallVolume * 4^(3+j)) * R^(3+j)) := by
  have hint : Integrable (fun y : Spatial.EuclideanSpace3 =>
      ‖y‖^j * (C * cutoffOverlapEnvelope R y)) := by
    simpa only [mul_left_comm] using (cutoffOverlapEnvelope_moment_integrable R j).const_mul C
  have hg (y : Spatial.EuclideanSpace3) :
      0 ≤ C * cutoffOverlapEnvelope R y ∧ C * cutoffOverlapEnvelope R y ≤ C :=
    ⟨mul_nonneg hC (cutoffOverlapEnvelope_nonneg R y),
      mul_le_of_le_one_right hC (cutoffOverlapEnvelope_le_one R y)⟩
  obtain ⟨hi,hb⟩ := Spatial.gaussian_localized_integrable_and_integral_bound
    f hf B (fun y => C*cutoffOverlapEnvelope R y) j hc hs hC hsep hg hint hbound
  refine ⟨hi, ?_⟩
  have hdim : Module.finrank ℝ Spatial.EuclideanSpace3 = 3 := by
    simp [Spatial.EuclideanSpace3]
  rw [hdim] at hb
  have hfactor : (∫ y : Spatial.EuclideanSpace3, ‖y‖^j * (C*cutoffOverlapEnvelope R y)) =
      C * ∫ y : Spatial.EuclideanSpace3, ‖y‖^j * cutoffOverlapEnvelope R y := by
    simp_rw [mul_left_comm (‖_‖^j) C]
    exact integral_const_mul _ _
  rw [hfactor] at hb
  calc
    _ ≤ C * (s^(3+j))⁻¹ * Spatial.gaussianMoment (V := Spatial.EuclideanSpace3) j c +
        Real.exp (-c*s^2) * (C * ∫ y : Spatial.EuclideanSpace3,
          ‖y‖^j * cutoffOverlapEnvelope R y) := hb
    _ = C * (s^(3+j))⁻¹ * Spatial.gaussianMoment (V := Spatial.EuclideanSpace3) j c +
        (Real.exp (-c*s^2)*C) * ∫ y : Spatial.EuclideanSpace3,
          ‖y‖^j * cutoffOverlapEnvelope R y := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (cutoffOverlapEnvelope_moment_bound R hR j)
      (mul_nonneg (Real.exp_pos (-c*s^2)).le hC))

end Spatial.Analysis
