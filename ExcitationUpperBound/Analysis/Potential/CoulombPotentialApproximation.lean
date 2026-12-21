import ExcitationUpperBound.Analysis.Potential.CoulombPotentialBound
import ExcitationUpperBound.Analysis.SimultaneousLpApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! The source near/far estimate gives uniform convergence from simultaneous L1/L3 approximation. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Spatial.Analysis
private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

lemma coulombPotential_sub {ρ σ : Spatial.EuclideanSpace3 → ℂ}
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume)
    (x : Spatial.EuclideanSpace3) :
    coulombPotential (ρ - σ) x = coulombPotential ρ x - coulombPotential σ x := by
  unfold coulombPotential
  simp_rw [Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_coulombPotential hρ₁ hρ₃ x)
    (integrable_coulombPotential hσ₁ hσ₃ x)

/-- The same representative is compared in both actual Lp classes. -/
lemma norm_coulombPotential_sub_le {ρ σ : Spatial.EuclideanSpace3 → ℂ}
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume)
    (x : Spatial.EuclideanSpace3) :
    ‖coulombPotential ρ x - coulombPotential σ x‖ ≤
      (8 * Real.pi / 3) ^ (2 / 3 : ℝ) * ‖hρ₃.toLp ρ - hσ₃.toLp σ‖ +
        ‖hρ₁.toLp ρ - hσ₁.toLp σ‖ := by
  rw [← coulombPotential_sub hρ₁ hρ₃ hσ₁ hσ₃ x]
  have hb := norm_coulombPotential_le (hρ₁.sub hσ₁) (hρ₃.sub hσ₃) 1 (by norm_num) x
  change ‖coulombPotential (ρ - σ) x‖ ≤
    ((8 * Real.pi / 3) ^ (2 / 3 : ℝ) * 1) * ‖(hρ₃.sub hσ₃).toLp (ρ - σ)‖ +
      (1 : ℝ)⁻¹ * ‖(hρ₁.sub hσ₁).toLp (ρ - σ)‖ at hb
  rw [MemLp.toLp_sub, MemLp.toLp_sub] at hb
  simpa only [mul_one, inv_one, one_mul] using hb

/-- The fixed cutoff/mollifier compact sequence gives uniform convergence of the actual potentials. -/
theorem exists_uniform_compactCoulomb_approximation {ρ : Spatial.EuclideanSpace3 → ℂ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    ∃ φ : ℕ → CompactSchwartzTest,
      TendstoUniformly (fun n => coulombPotential (φ n).val) (coulombPotential ρ) atTop := by
  let p : Bool → ℝ≥0∞ := fun b => if b then 3 else 1
  letI (b : Bool) : Fact (1 ≤ p b) := by cases b <;> dsimp [p] <;> infer_instance
  have hp : ∀ b, p b ≠ ⊤ := by intro b; cases b <;> norm_num [p]
  have hu : ∀ b, MemLp ρ (p b) volume := by
    intro b
    cases b
    · exact h₁
    · exact h₃
  obtain ⟨φ, hφ⟩ := exists_simultaneous_compactSchwartzTest_approximation p hp ρ hu
  have hn₁ : Tendsto (fun n => ‖((φ n).val.memLp 1 volume).toLp (φ n).val - h₁.toLp ρ‖)
      atTop (𝓝 0) := by
    have hh := (tendsto_iff_dist_tendsto_zero).mp (hφ false)
    change Tendsto (fun n => dist
      (((φ n).val.memLp 1 volume).toLp (φ n).val) (h₁.toLp ρ)) atTop (𝓝 0) at hh
    simpa only [dist_eq_norm] using hh
  have hn₃ : Tendsto (fun n => ‖((φ n).val.memLp 3 volume).toLp (φ n).val - h₃.toLp ρ‖)
      atTop (𝓝 0) := by
    have hh := (tendsto_iff_dist_tendsto_zero).mp (hφ true)
    change Tendsto (fun n => dist
      (((φ n).val.memLp 3 volume).toLp (φ n).val) (h₃.toLp ρ)) atTop (𝓝 0) at hh
    simpa only [dist_eq_norm] using hh
  have hb : Tendsto (fun n => (8 * Real.pi / 3) ^ (2 / 3 : ℝ) *
      ‖((φ n).val.memLp 3 volume).toLp (φ n).val - h₃.toLp ρ‖ +
        ‖((φ n).val.memLp 1 volume).toLp (φ n).val - h₁.toLp ρ‖) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      (hn₃.const_mul ((8 * Real.pi / 3) ^ (2 / 3 : ℝ))).add hn₁
  refine ⟨φ, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [hb.eventually (Iio_mem_nhds hε)] with n hn
  intro x
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt (norm_coulombPotential_sub_le
    ((φ n).val.memLp 1 volume) ((φ n).val.memLp 3 volume) h₁ h₃ x) hn

end Spatial.Analysis
