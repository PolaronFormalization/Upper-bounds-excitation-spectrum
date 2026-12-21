import ExcitationUpperBound.Analysis.Potential.YukawaConvolutionContinuity
import ExcitationUpperBound.Analysis.Potential.YukawaSmallBall
import ExcitationUpperBound.Analysis.Potential.CoulombPotentialBound

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

lemma yukawaKernel_tendsto_zero_parameter (μ : ℕ → ℝ)
    (hμ : Tendsto μ atTop (𝓝 0)) (x : Spatial.EuclideanSpace3) :
    Tendsto (fun n => yukawaKernel (μ n) x) atTop
      (𝓝 ((4 * Real.pi)⁻¹ * ‖x‖⁻¹)) := by
  have hs := (Real.continuous_sqrt.tendsto 0).comp hμ
  have hn : Tendsto (fun n => -(Real.sqrt (μ n) * ‖x‖)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, zero_mul, neg_zero] using (hs.mul_const ‖x‖).neg
  have he := (Real.continuous_exp.tendsto 0).comp hn
  have ht := he.div_const (4 * Real.pi * ‖x‖)
  simpa only [Function.comp_def, Real.sqrt_zero, zero_mul, neg_zero, Real.exp_zero,
    yukawaKernel, yukawaRadialProfile, one_div, mul_inv] using ht

/-- The spatial half of the Coulomb inverse identification, on the actual
absolutely convergent integrals, including the exact factor 1/(4*pi). -/
theorem yukawaConvolution_tendsto_coulomb (μ : ℕ → ℝ)
    (hμ : Tendsto μ atTop (𝓝 0)) {ρ : Spatial.EuclideanSpace3 → ℂ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume)
    (x : Spatial.EuclideanSpace3) :
    Tendsto (fun n => yukawaConvolution (μ n) ρ x) atTop
      (𝓝 (((4 * Real.pi)⁻¹ : ℝ) • coulombPotential ρ x)) := by
  let b := fun y : Spatial.EuclideanSpace3 =>
    (4 * Real.pi)⁻¹ * ‖(‖x-y‖⁻¹ : ℂ) * ρ y‖
  have hb : Integrable b volume :=
    (integrable_coulombPotential h₁ h₃ x).norm.const_mul _
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun y => (yukawaKernel (μ n) (x-y) : ℂ) * ρ y) volume :=
    ((measurable_yukawaKernel (μ n)).comp (measurable_const.sub measurable_id)).complex_ofReal.aestronglyMeasurable.mul
      h₁.aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ y ∂volume,
      ‖(yukawaKernel (μ n) (x-y) : ℂ) * ρ y‖ ≤ b y := by
    filter_upwards [] with y
    simp only [b, norm_mul, Complex.ofReal_inv, norm_inv, Complex.norm_real, norm_norm, Real.norm_of_nonneg
      (yukawaKernel_nonneg (μ n) (x-y)), Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact (mul_le_mul_of_nonneg_right (yukawaKernel_le_inverse_norm (μ n) (x-y)) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
  have ht : ∀ᵐ y ∂volume, Tendsto (fun n => (yukawaKernel (μ n) (x-y) : ℂ) * ρ y) atTop
      (𝓝 (((4 * Real.pi)⁻¹ : ℝ) • ((‖x-y‖⁻¹ : ℂ) * ρ y))) := by
    filter_upwards [] with y
    have h := ((Complex.continuous_ofReal.tendsto _).comp
      (yukawaKernel_tendsto_zero_parameter μ hμ (x-y))).mul_const (ρ y)
    simpa only [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_inv, Complex.real_smul, mul_assoc] using h
  have hi := tendsto_integral_of_dominated_convergence b (fun n => hm n) hb hbound ht
  simpa only [yukawaConvolution, integral_smul, coulombPotential] using hi

end Spatial.Analysis
