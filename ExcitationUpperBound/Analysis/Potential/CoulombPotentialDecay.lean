import ExcitationUpperBound.Analysis.Potential.CoulombPotentialContinuity
import ExcitationUpperBound.Analysis.CompactCoulombDecay
import ExcitationUpperBound.Analysis.Potential.CoulombPotentialApproximation
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! The actual Coulomb potential of an L1/L3 density is continuous and vanishes
at infinity, by the verified simultaneous compact approximation. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Spatial.Analysis
private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The source C0 conclusion for the same actual L1/L3 density representative. -/
theorem coulombPotential_continuous_vanishes {ρ : Spatial.EuclideanSpace3 → ℂ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    Continuous (coulombPotential ρ) ∧
      Tendsto (coulombPotential ρ) (cocompact Spatial.EuclideanSpace3) (𝓝 0) := by
  obtain ⟨φ, hφ⟩ := exists_uniform_compactCoulomb_approximation h₁ h₃
  refine ⟨hφ.continuous (Eventually.of_forall (fun n =>
    continuous_coulombPotential_compactTest (φ n))).frequently, ?_⟩
  exact hφ.tendsto_of_eventually_tendsto
    (Eventually.of_forall (fun n => coulombPotential_compactTest_tendsto_zero (φ n)))
    tendsto_const_nhds

/-- The actual essentially bounded class is constructed from the pointwise estimate. -/
theorem coulombPotential_memLp_top {ρ : Spatial.EuclideanSpace3 → ℂ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    MemLp (coulombPotential ρ) ∞ volume := by
  apply memLp_top_of_bound (coulombPotential_continuous_vanishes h₁ h₃).1.aestronglyMeasurable
    ((8 * Real.pi / 3) ^ (2 / 3 : ℝ) * ‖h₃.toLp ρ‖ + ‖h₁.toLp ρ‖)
  exact Eventually.of_forall (fun x => by
    simpa only [mul_one, inv_one, one_mul] using
      norm_coulombPotential_le h₁ h₃ 1 (by norm_num) x)

/-- Exactly the blueprint L-infinity estimate, on the constructed actual L-infinity class. -/
theorem norm_coulombPotential_top_le {ρ : Spatial.EuclideanSpace3 → ℂ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) (R : ℝ) (hR : 0 < R) :
    ‖(coulombPotential_memLp_top h₁ h₃).toLp (coulombPotential ρ)‖ ≤
      ((8 * Real.pi / 3) ^ (2 / 3 : ℝ) * R) * ‖h₃.toLp ρ‖ + R⁻¹ * ‖h₁.toLp ρ‖ := by
  rw [Lp.norm_toLp, eLpNorm_exponent_top (coulombPotential_memLp_top h₁ h₃).aestronglyMeasurable]
  have hb := eLpNormEssSup_le_of_ae_bound (μ := (volume : Measure Spatial.EuclideanSpace3))
    (Eventually.of_forall (norm_coulombPotential_le h₁ h₃ R hR))
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  simpa only [ENNReal.toReal_ofReal (show 0 ≤
    ((8 * Real.pi / 3) ^ (2 / 3 : ℝ) * R) * ‖h₃.toLp ρ‖ + R⁻¹ * ‖h₁.toLp ρ‖ by positivity)] using hr

end Spatial.Analysis
