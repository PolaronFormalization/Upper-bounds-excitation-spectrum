import ExcitationUpperBound.Analysis.SharpFourierCutoff
import StrongCoupling.Spatial.Analysis.L2Domination

/-! Strong convergence of the actual physical sharp Fourier cutoffs. -/

noncomputable section
set_option autoImplicit false

namespace Spatial.Analysis

open MeasureTheory Filter
open scoped Topology

theorem momentumBallProjection_nat_tendsto (f : OnePhonon) :
    Tendsto (fun n : ℕ => momentumBallProjection ((n : ℝ) + 1) f) atTop (𝓝 f) := by
  let fs := fun (n : ℕ) (k : Spatial.EuclideanSpace3) =>
    momentumBallIndicator ((n : ℝ) + 1) k * f k
  have hm (n : ℕ) : AEStronglyMeasurable (fs n) volume :=
    (momentumBallIndicator_measurable _).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)
  have hp : ∀ᵐ k : Spatial.EuclideanSpace3 ∂volume,
      Tendsto (fun n : ℕ => fs n k) atTop (𝓝 (f k)) := by
    filter_upwards [] with k
    apply tendsto_const_nhds.congr'
    have hh : ∀ᶠ n : ℕ in atTop, ‖k‖ ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖k‖)
    filter_upwards [hh] with n hn
    have hnk : ‖k‖ ≤ (n : ℝ) + 1 := by linarith
    simp only [fs, momentumBallIndicator, if_pos hnk, one_mul]
  have hb (n : ℕ) : ∀ᵐ k : Spatial.EuclideanSpace3 ∂volume, ‖fs n k‖ ≤ ‖f k‖ := by
    filter_upwards [] with k
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (momentumBallIndicator_norm_le _ k)
      (norm_nonneg (f k))).trans_eq (one_mul _)
  obtain ⟨hs, hf, ht⟩ := dominated_l2_convergence (𝕜 := ℂ) (μ := volume)
    (fs := fs) (f := fun k => f k) (g := fun k => ‖f k‖) hm hp
    (Lp.stronglyMeasurable f).norm.measurable
    ((Lp.memLp f).integrable_norm_pow (p := 2) (by norm_num)) hb
  have he (n : ℕ) : (hs n).toLp (fs n) = momentumBallProjection ((n : ℝ) + 1) f := by
    apply Lp.ext
    exact (hs n).coeFn_toLp.trans (momentumBallProjection_ae _ f).symm
  have he0 : hf.toLp (fun k => f k) = f := by
    apply Lp.ext
    exact hf.coeFn_toLp
  simpa only [he, he0] using tendsto_iff_norm_sub_tendsto_zero.mpr ht

theorem sharpFourierCutoff_nat_tendsto (f : OnePhonon) :
    Tendsto (fun n : ℕ => sharpFourierCutoff ((n : ℝ) + 1) f) atTop (𝓝 f) := by
  have h := ((physicalFourierUnitary (H := ℂ)).symm.continuous.tendsto
    (physicalFourierUnitary (H := ℂ) f)).comp
      (momentumBallProjection_nat_tendsto (physicalFourierUnitary (H := ℂ) f))
  have h' := h
  simp only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] at h'
  convert! h' using 1

end Spatial.Analysis
