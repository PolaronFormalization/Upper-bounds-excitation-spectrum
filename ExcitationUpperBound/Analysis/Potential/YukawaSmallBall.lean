import ExcitationUpperBound.Analysis.Potential.YukawaKernel
import ExcitationUpperBound.Analysis.Radial.RadialPowerIntegrals

/-! The uniform quadratic small-ball mass bound behind the source's
O(epsilon) boundary error in the weak Yukawa derivative argument. -/
noncomputable section
open MeasureTheory Set Metric
namespace Spatial.Analysis

lemma yukawaKernel_le_inverse_norm (μ : ℝ) (x : Spatial.EuclideanSpace3) :
    yukawaKernel μ x ≤ (4 * Real.pi)⁻¹ * ‖x‖⁻¹ := by
  have he : Real.exp (-(Real.sqrt μ * ‖x‖)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
  calc
    yukawaKernel μ x ≤ 1 / (4 * Real.pi * ‖x‖) :=
      div_le_div_of_nonneg_right he (by positivity)
    _ = _ := by simp only [one_div, mul_inv]

/-- One constant works for every positive elliptic parameter and ball radius. -/
theorem exists_yukawaSmallBall_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : ℝ, 0 < μ → ∀ R : ℝ, 0 < R →
      (∫ x : Spatial.EuclideanSpace3 in ball 0 R, yukawaKernel μ x) ≤ C * R ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := interior_power_integrable_bound 1 (by norm_num) (by norm_num)
  have hc : 0 ≤ (4 * Real.pi)⁻¹ := by positivity
  refine ⟨(4 * Real.pi)⁻¹ * C, mul_nonneg hc hC, ?_⟩
  intro μ hμ R hR
  have hi : IntegrableOn (fun x : Spatial.EuclideanSpace3 => ‖x‖⁻¹) (ball 0 R) volume := by
    simpa only [Real.rpow_neg_one] using (hbound R hR).1
  have hb : (∫ x : Spatial.EuclideanSpace3 in ball 0 R, ‖x‖⁻¹) ≤ C * R ^ 2 := by
    simpa only [Real.rpow_neg_one, show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two]
      using (hbound R hR).2
  calc
    _ ≤ ∫ x : Spatial.EuclideanSpace3 in ball 0 R, (4 * Real.pi)⁻¹ * ‖x‖⁻¹ :=
      integral_mono_ae (yukawaKernel_integrable hμ).integrableOn (hi.const_mul _)
        (Filter.Eventually.of_forall (yukawaKernel_le_inverse_norm μ))
    _ = (4 * Real.pi)⁻¹ * ∫ x : Spatial.EuclideanSpace3 in ball 0 R, ‖x‖⁻¹ :=
      integral_const_mul _ _
    _ ≤ (4 * Real.pi)⁻¹ * (C * R ^ 2) := mul_le_mul_of_nonneg_left hb hc
    _ = _ := by ring

/-- Multiplying the mass of a radius-three-epsilon ball by epsilon⁻¹
leaves a bound linear in epsilon, with an actual finite uniform constant. -/
theorem exists_yukawaSmallBall_scaled_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : ℝ, 0 < μ → ∀ ε : ℝ, 0 < ε →
      ε⁻¹ * (∫ x : Spatial.EuclideanSpace3 in ball 0 (3 * ε), yukawaKernel μ x) ≤ C * ε := by
  obtain ⟨C, hC, hb⟩ := exists_yukawaSmallBall_bound
  refine ⟨9 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro μ hμ ε hε
  calc
    _ ≤ ε⁻¹ * (C * (3 * ε) ^ 2) :=
      mul_le_mul_of_nonneg_left (hb μ hμ (3 * ε) (by positivity)) (inv_nonneg.mpr hε.le)
    _ = _ := by field_simp [hε.ne']; ring

end Spatial.Analysis
