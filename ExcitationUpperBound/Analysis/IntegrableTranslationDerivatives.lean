import ExcitationUpperBound.Analysis.CompactElectronTranslationDerivatives
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Strong L¹ derivatives from integrably dominated ordinary derivatives

The difference quotients of a translated function are bounded by the
ordinary derivative along the translation line. Dominated convergence
then proves convergence in the actual Bochner L¹ norm.
-/

noncomputable section

namespace Spatial.Analysis

open MeasureTheory Filter Set Metric
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem translation_difference_quotient_bound
    (F D : Spatial.EuclideanSpace3 → H) (v : Spatial.EuclideanSpace3) (B : Spatial.EuclideanSpace3 → ℝ)
    (hder : ∀ x t, HasDerivAt (fun s : ℝ => F (x + s • v)) (D (x + t • v)) t)
    (hbound : ∀ x (t : ℝ), |t| < 1 → ‖D (x + t • v)‖ ≤ B x)
    (x : Spatial.EuclideanSpace3) {t : ℝ} (ht : |t| < 1) :
    ‖t⁻¹ • (F (x + t • v) - F x)‖ ≤ B x := by
  have hB : 0 ≤ B x := (norm_nonneg _).trans (by simpa using hbound x 0 (by simp))
  by_cases ht0 : t = 0
  · simpa [ht0] using hB
  have hdiff : ‖F (x + t • v) - F x‖ ≤ B x * |t| := by
    have h := (convex_ball (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s : ℝ => F (x + s • v))
      (f' := fun s : ℝ => D (x + s • v))
      (fun s _ => (hder x s).hasDerivWithinAt)
      (fun s hs => hbound x s (by simpa using hs))
      (by simp : (0 : ℝ) ∈ ball 0 1) (by simpa using ht)
    simpa using h
  rw [norm_smul, norm_inv, Real.norm_eq_abs]
  calc
    |t|⁻¹ * ‖F (x + t • v) - F x‖ ≤ |t|⁻¹ * (B x * |t|) :=
      mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr (abs_nonneg t))
    _ = B x := by field_simp [ht0]

/-- Actual Bochner L¹ translation differentiation, proved directly from
an integrable bound on ordinary derivatives near the translation origin. -/
theorem integrable_translation_hasDerivAt
    (F D : Spatial.EuclideanSpace3 → H) (v : Spatial.EuclideanSpace3) (B : Spatial.EuclideanSpace3 → ℝ)
    (hF : Integrable F) (hD : Integrable D) (hB : Integrable B)
    (hder : ∀ x t, HasDerivAt (fun s : ℝ => F (x + s • v)) (D (x + t • v)) t)
    (hbound : ∀ x (t : ℝ), |t| < 1 → ‖D (x + t • v)‖ ≤ B x) :
    HasDerivAt
      (fun t : ℝ => bochnerTranslationL1 (t • v)
        ((memLp_one_iff_integrable.mpr hF).toLp F))
      ((memLp_one_iff_integrable.mpr hD).toLp D) 0 := by
  let f : Lp H 1 (volume : Measure Spatial.EuclideanSpace3) :=
    (memLp_one_iff_integrable.mpr hF).toLp F
  let d : Lp H 1 (volume : Measure Spatial.EuclideanSpace3) :=
    (memLp_one_iff_integrable.mpr hD).toLp D
  let q (t : ℝ) (x : Spatial.EuclideanSpace3) := t⁻¹ • (F (x + t • v) - F x) - D x
  have hf : f =ᵐ[volume] F := MemLp.coeFn_toLp _
  have hd : d =ᵐ[volume] D := MemLp.coeFn_toLp _
  have hq_meas (t : ℝ) : AEStronglyMeasurable (q t) volume := by
    exact (((hF.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume (t • v)).quasiMeasurePreserving).sub
        hF.aestronglyMeasurable).const_smul t⁻¹).sub hD.aestronglyMeasurable
  have hq_bound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂volume, ‖‖q t x‖‖ ≤ B x + ‖D x‖ := by
    have hb : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
      simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
    have he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < 1 := hb.filter_mono nhdsWithin_le_nhds
    filter_upwards [he] with t ht
    exact Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add
        (translation_difference_quotient_bound F D v B hder hbound x ht) le_rfl))
  have hq_lim : ∀ᵐ x ∂volume,
      Tendsto (fun t : ℝ => ‖q t x‖) (𝓝[≠] 0) (𝓝 (0 : ℝ)) := by
    exact Eventually.of_forall (fun x => by
      have hs := (hder x 0).tendsto_slope_zero
      have hs' : Tendsto (fun t : ℝ => t⁻¹ • (F (x + t • v) - F x))
          (𝓝[≠] 0) (𝓝 (D x)) := by simpa using hs
      simpa [q] using (hs'.sub_const (D x)).norm)
  have hi := tendsto_integral_filter_of_dominated_convergence
    (fun x => B x + ‖D x‖)
    (Eventually.of_forall (fun t => (hq_meas t).norm)) hq_bound (hB.add hD.norm) hq_lim
  have heq (t : ℝ) :
      ‖t⁻¹ • (bochnerTranslationL1 (t • v) f - f) - d‖ = ∫ x, ‖q t x‖ := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    have hp := (measurePreserving_add_right (volume : Measure Spatial.EuclideanSpace3)
      (t • v)).quasiMeasurePreserving
    filter_upwards [Lp.coeFn_sub (t⁻¹ • (bochnerTranslationL1 (t • v) f - f)) d,
      Lp.coeFn_smul t⁻¹ (bochnerTranslationL1 (t • v) f - f),
      Lp.coeFn_sub (bochnerTranslationL1 (t • v) f) f,
      bochnerTranslationL1_ae (t • v) f, hp.ae hf, hf, hd]
      with x hsub hsmul hdiff htrans hft hx hdx
    simp only [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hdiff, htrans, hft, hx, hdx, q]
  have hz : bochnerTranslationL1 (H := H) 0 f = f := by
    apply Lp.ext
    simpa using bochnerTranslationL1_ae (H := H) 0 f
  rw [hasDerivAt_iff_tendsto_slope_zero]
  change Tendsto (fun t : ℝ => t⁻¹ •
    (bochnerTranslationL1 ((0 + t) • v) f - bochnerTranslationL1 (0 • v) f))
    (𝓝[≠] 0) (𝓝 d)
  simp only [zero_add, zero_smul, hz]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp_rw [heq]
  simpa only [integral_zero] using hi

end Spatial.Analysis
