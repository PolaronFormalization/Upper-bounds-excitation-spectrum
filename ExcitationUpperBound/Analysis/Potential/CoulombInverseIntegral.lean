import ExcitationUpperBound.Analysis.Potential.CoulombFourierLimit
import ExcitationUpperBound.Analysis.Potential.YukawaInverseIntegral
import ExcitationUpperBound.Analysis.Potential.YukawaCoulombLimit

/-! Zeroth-order Coulomb inverse-integral identification by the verified
positive-mass Yukawa formulas. Weighted moments and derivatives are subsequent
obligations of the full blueprint node. The potential is not assumed L². -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

theorem coulombPotential_eq_fourierInvIntegral (ρ : Spatial.EuclideanSpace3 → ℂ)
    (h1 : Integrable ρ volume) (h2 : MemLp ρ 2 volume) (h3 : MemLp ρ 3 volume)
    (x : Spatial.EuclideanSpace3) :
    coulombPotential ρ x = (4 * Real.pi : ℝ) •
      physicalFourierInvIntegral (fun k => (‖k‖⁻¹ ^ 2 : ℝ) • physicalFourierIntegral ρ k) x := by
  let μ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hp (n : ℕ) : 0 < μ n := by dsimp [μ]; positivity
  have ht : Tendsto μ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hf := physicalFourierInvIntegral_coulombResolvent_tendsto ρ h1 h2 μ hp ht x
  have he (n : ℕ) : physicalFourierInvIntegral (coulombResolventFourier ρ (μ n)) x =
      yukawaConvolution (μ n) ρ x := by
    exact congrFun (physicalFourierInvIntegral_yukawa (μ n) (hp n) ρ h1 h2
      (integrable_coulombResolventFourier ρ h1 h2 (hp n))) x
  have hs := yukawaConvolution_tendsto_coulomb μ ht
    (memLp_one_iff_integrable.mpr h1) h3 x
  have hid := tendsto_nhds_unique (hf.congr' (Eventually.of_forall he)) hs
  rw [hid, smul_smul, mul_inv_cancel₀ (by positivity : (4 * Real.pi : ℝ) ≠ 0), one_smul]

end Spatial.Analysis
