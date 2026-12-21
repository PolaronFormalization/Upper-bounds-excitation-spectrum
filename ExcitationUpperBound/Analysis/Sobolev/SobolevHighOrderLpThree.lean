import ExcitationUpperBound.Analysis.Sobolev.SobolevDerivativeRepresentatives

/-! The application adapter H^(r+2) → L³ on the original zeroth L² class.
Its bound comes from the actual inverse Fourier representative; no order
restriction or new Sobolev carrier is introduced. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

theorem sobolevHighOrder_memLp_three {r : ℕ} (g : SobolevWeakSpace (r + 2)) :
    MemLp (g.val (SobolevMultiIndex.zero (r + 2))) 3
      (volume : Measure Spatial.EuclideanSpace3) := by
  let u := g.val (SobolevMultiIndex.zero (r + 2))
  let F := physicalFourierUnitary u
  have hFnorm : Integrable (fun k => ‖F k‖) volume := by
    simpa only [pow_zero, one_mul] using integrable_fourier_norm_moment (Nat.zero_le r) g
  have hF : Integrable F volume := (integrable_norm_iff (Lp.aestronglyMeasurable F)).mp hFnorm
  let C : ℝ := dilationAmplitude (2 * Real.pi) * ∫ k, ‖F k‖
  have hb : ∀ᵐ x ∂volume, ‖u x‖ ≤ C := by
    filter_upwards [sobolevClassicalRepresentative_ae g] with x hx
    change sobolevClassicalRepresentative g x = u x at hx
    rw [← hx]
    exact physicalFourierInvIntegral_norm_bound F hF x
  have hi2 : Integrable (fun x => ‖u x‖ ^ (2 : ℕ)) volume :=
    (Lp.memLp u).integrable_norm_pow (by norm_num)
  have hi3 : Integrable (fun x => ‖u x‖ ^ (3 : ℕ)) volume := by
    apply (hi2.const_mul C).mono' ((Lp.aestronglyMeasurable u).norm.pow 3)
    filter_upwards [hb] with x hx
    change ‖‖u x‖ ^ (3 : ℕ)‖ ≤ C * ‖u x‖ ^ (2 : ℕ)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
    calc
      ‖u x‖ ^ 3 = ‖u x‖ * ‖u x‖ ^ 2 := by ring
      _ ≤ C * ‖u x‖ ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  apply (integrable_norm_rpow_iff (Lp.aestronglyMeasurable u)
    (by norm_num : (3 : ENNReal) ≠ 0) (by norm_num : (3 : ENNReal) ≠ ⊤)).mp
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using hi3

end Spatial.Analysis
