import ExcitationUpperBound.Analysis.Potential.CoulombFourierIntegrability
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Positive-mass Fourier resolvents converge in the ordinary inverse
integrals. The limiting inverse-square multiplier is used in L¹ only. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

def coulombResolventFourier (ρ : Spatial.EuclideanSpace3 → ℂ) (μ : ℝ)
    (k : Spatial.EuclideanSpace3) : ℂ :=
  (‖k‖ ^ 2 + μ)⁻¹ • physicalFourierIntegral ρ k

private lemma coulombResolventFourier_aestronglyMeasurable
    (ρ : Spatial.EuclideanSpace3 → ℂ) (h1 : Integrable ρ volume) (μ : ℝ) :
    AEStronglyMeasurable (coulombResolventFourier ρ μ) volume := by
  have hm : Measurable (fun k : Spatial.EuclideanSpace3 => (‖k‖ ^ 2 + μ)⁻¹) :=
    ((measurable_norm.pow_const (2 : ℕ)).add_const μ).fun_inv
  change AEStronglyMeasurable
    (fun k => (‖k‖ ^ 2 + μ)⁻¹ • physicalFourierIntegral ρ k) volume
  simpa only [Pi.smul_def'] using hm.aestronglyMeasurable.smul
    (physicalFourierIntegral_continuous ρ h1).aestronglyMeasurable

private lemma coulombResolventFourier_norm_le
    (ρ : Spatial.EuclideanSpace3 → ℂ) {μ : ℝ} (hμ : 0 < μ)
    (k : Spatial.EuclideanSpace3) (hk : k ≠ 0) :
    ‖coulombResolventFourier ρ μ k‖ ≤
      ‖((‖k‖⁻¹) ^ 2 : ℝ) • physicalFourierIntegral ρ k‖ := by
  have hs : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
  have hi : (‖k‖ ^ 2 + μ)⁻¹ ≤ (‖k‖⁻¹) ^ 2 := by
    simpa only [inv_pow] using inv_anti₀ hs (le_add_of_nonneg_right hμ.le)
  change ‖(‖k‖ ^ 2 + μ)⁻¹ • physicalFourierIntegral ρ k‖ ≤ _
  rw [norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (add_nonneg (sq_nonneg _) hμ.le)),
    Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)

private lemma ae_frequency_ne_zero : ∀ᵐ k : Spatial.EuclideanSpace3 ∂volume, k ≠ 0 := by
  rw [ae_iff]
  simp

theorem integrable_coulombResolventFourier
    (ρ : Spatial.EuclideanSpace3 → ℂ) (h1 : Integrable ρ volume)
    (h2 : MemLp ρ 2 volume) {μ : ℝ} (hμ : 0 < μ) :
    Integrable (coulombResolventFourier ρ μ) volume := by
  apply (integrable_inverse_sq_physicalFourierIntegral ρ h1 h2).norm.mono'
    (coulombResolventFourier_aestronglyMeasurable ρ h1 μ)
  filter_upwards [ae_frequency_ne_zero] with k hk
  exact coulombResolventFourier_norm_le ρ hμ k hk

/-- Pointwise convergence of the actual ordinary inverse Fourier integrals,
with the exact existing physical phase and normalization amplitude. -/
theorem physicalFourierInvIntegral_coulombResolvent_tendsto
    (ρ : Spatial.EuclideanSpace3 → ℂ) (h1 : Integrable ρ volume)
    (h2 : MemLp ρ 2 volume) (μ : ℕ → ℝ) (hμ : ∀ n, 0 < μ n)
    (ht : Tendsto μ atTop (𝓝 0)) (x : Spatial.EuclideanSpace3) :
    Tendsto (fun n => physicalFourierInvIntegral (coulombResolventFourier ρ (μ n)) x)
      atTop (𝓝 (physicalFourierInvIntegral
        (fun k => ((‖k‖⁻¹) ^ 2 : ℝ) • physicalFourierIntegral ρ k) x)) := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun k : Spatial.EuclideanSpace3 =>
      physicalPhase (-x) k • coulombResolventFourier ρ (μ n) k) volume := by
    simpa only [Pi.smul_def'] using (continuous_physicalPhase (-x)).aestronglyMeasurable.smul
      (coulombResolventFourier_aestronglyMeasurable ρ h1 (μ n))
  have hb (n : ℕ) : ∀ᵐ k : Spatial.EuclideanSpace3 ∂volume,
      ‖physicalPhase (-x) k • coulombResolventFourier ρ (μ n) k‖ ≤
        ‖((‖k‖⁻¹) ^ 2 : ℝ) • physicalFourierIntegral ρ k‖ := by
    filter_upwards [ae_frequency_ne_zero] with k hk
    rw [norm_smul, physicalPhase_norm, one_mul]
    exact coulombResolventFourier_norm_le ρ (hμ n) k hk
  have hl : ∀ᵐ k : Spatial.EuclideanSpace3 ∂volume,
      Tendsto (fun n => physicalPhase (-x) k • coulombResolventFourier ρ (μ n) k) atTop
        (𝓝 (physicalPhase (-x) k •
          (((‖k‖⁻¹) ^ 2 : ℝ) • physicalFourierIntegral ρ k))) := by
    filter_upwards [ae_frequency_ne_zero] with k hk
    have hs : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
    have hbase : Tendsto (fun n => ‖k‖ ^ 2 + μ n) atTop (𝓝 (‖k‖ ^ 2)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := ‖k‖ ^ 2)).add ht
    have hinv := hbase.inv₀ hs.ne'
    have hp := (tendsto_const_nhds (x := physicalPhase (-x) k)).smul
      (hinv.smul_const (physicalFourierIntegral ρ k))
    simpa only [coulombResolventFourier, inv_pow] using hp
  have hlim := tendsto_integral_of_dominated_convergence
    (fun k => ‖((‖k‖⁻¹) ^ 2 : ℝ) • physicalFourierIntegral ρ k‖) hm
    (integrable_inverse_sq_physicalFourierIntegral ρ h1 h2).norm hb hl
  simpa only [physicalFourierInvIntegral] using hlim.const_smul (dilationAmplitude (2 * Real.pi) : ℂ)

end Spatial.Analysis
