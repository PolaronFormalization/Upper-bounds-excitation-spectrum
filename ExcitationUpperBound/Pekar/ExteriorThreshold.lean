import ExcitationUpperBound.Pekar.EulerPotential
import ExcitationUpperBound.Pekar.Virial
import Mathlib.Topology.MetricSpace.Bounded

/-! The explicit exterior radius at which the original Euler potential is
below the positive spectral gap used in the Pekar barrier comparison. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Spatial.Analysis

lemma pekarCoulombPotential_tendsto_zero (u : SobolevWeakSpace 1) :
    Tendsto (pekarCoulombPotential u)
      (cocompact Spatial.EuclideanSpace3) (𝓝 0) := by
  have hC := (coulombPotential_continuous_vanishes
    (sobolevCoulombDensity_memLp_one u).ofReal
    (sobolevCoulombDensity_memLp_three u).ofReal).2
  have h := (tendsto_const_nhds (x := (1 / (2 * Real.pi) : ℂ))).mul hC
  change Tendsto (pekarCoulombPotential u)
    (cocompact Spatial.EuclideanSpace3) (𝓝 ((1 / (2 * Real.pi) : ℂ) * 0)) at h
  simpa only [mul_zero] using h

/-- For every a below the true Yukawa mass sqrt(μ), the original Coulomb
potential is at most μ−a² beyond one explicit finite radius. -/
theorem exists_pekarCoulombPotential_exterior_threshold (u : SobolevWeakSpace 1)
    {a : ℝ} (ha : a ^ 2 < -3 * pekarMassEnergy 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Spatial.EuclideanSpace3,
      R ≤ ‖x‖ → (pekarCoulombPotential u x).re ≤
        -3 * pekarMassEnergy 1 - a ^ 2 := by
  let c : ℝ := -3 * pekarMassEnergy 1 - a ^ 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hzero := pekarCoulombPotential_tendsto_zero u
  have hball : Metric.ball (0 : ℂ) c ∈ 𝓝 0 := Metric.ball_mem_nhds 0 hc
  have hevent : ∀ᶠ x in cocompact Spatial.EuclideanSpace3,
      ‖pekarCoulombPotential u x‖ < c := by
    have h := hzero.eventually hball
    simpa only [Metric.mem_ball, dist_zero_right] using h
  obtain ⟨r, hr⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hevent
    (0 : Spatial.EuclideanSpace3)
  refine ⟨max (r + 1) 1, by positivity, ?_⟩
  intro x hx
  have hxr : r < ‖x‖ := by
    have hm : r + 1 ≤ max (r + 1) (1 : ℝ) := le_max_left _ _
    linarith
  have hsmall : ‖pekarCoulombPotential u x‖ < c :=
    hr (by
      change x ∉ Metric.closedBall 0 r
      simpa only [Metric.mem_closedBall, dist_zero_right] using not_le.mpr hxr)
  have hre : (pekarCoulombPotential u x).re ≤
      ‖pekarCoulombPotential u x‖ := Complex.re_le_norm _
  dsimp [c] at hsmall
  linarith

end Spatial.Analysis
