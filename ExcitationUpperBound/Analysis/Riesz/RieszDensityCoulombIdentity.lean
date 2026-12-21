import ExcitationUpperBound.Analysis.Potential.CoulombDensityApproximation
import ExcitationUpperBound.Analysis.Riesz.RieszCoulombNormalization

/-! The signed real Coulomb identity for every actual L¹∩L³ density, obtained
from one common real compact-test approximation. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Spatial.Analysis

private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

/-- The exact Coulomb normalization holds for arbitrary signed real densities;
nonnegativity is unnecessary. -/
theorem norm_rieszDual_density_sq_coulomb
    {ρ : Spatial.EuclideanSpace3 → ℝ}
    (h1 : MemLp ρ 1 volume) (h3 : MemLp ρ 3 volume) :
    ‖rieszDualSobolevOperator
        ((memLp_sixFifths_of_one_three h1 h3).ofReal (K := ℂ)
          |>.toLp (fun x => (ρ x : ℂ)))‖ ^ 2 =
      (1 / (4 * Real.pi)) * (coulombQuadraticPairing (fun x => (ρ x : ℂ))).re := by
  obtain ⟨φ, hreal, ht1, ht3, ht65⟩ := exists_real_coulombDensity_approximation ρ h1 h3
  have hc1 (n : ℕ) : MemLp ((φ n).val : Spatial.EuclideanSpace3 → ℂ) 1 volume :=
    (φ n).val.memLp 1 volume
  have hc3 (n : ℕ) : MemLp ((φ n).val : Spatial.EuclideanSpace3 → ℂ) 3 volume :=
    (φ n).val.memLp 3 volume
  have he1 (n : ℕ) : (hc1 n).toLp (φ n).val = CompactSchwartzTest.toLp 1 (φ n) :=
    Lp.ext ((hc1 n).coeFn_toLp.trans (CompactSchwartzTest.toLp_ae 1 (φ n)).symm)
  have he3 (n : ℕ) : (hc3 n).toLp (φ n).val = CompactSchwartzTest.toLp 3 (φ n) :=
    Lp.ext ((hc3 n).coeFn_toLp.trans (CompactSchwartzTest.toLp_ae 3 (φ n)).symm)
  have ht1' : Tendsto (fun n => (hc1 n).toLp (φ n).val) atTop
      (𝓝 (h1.ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ)))) := by
    simpa only [he1] using ht1
  have ht3' : Tendsto (fun n => (hc3 n).toLp (φ n).val) atTop
      (𝓝 (h3.ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ)))) := by
    simpa only [he3] using ht3
  have he := tendsto_coulombQuadraticPairing hc1 hc3 h1.ofReal h3.ofReal ht1' ht3'
  have heR := ((Complex.continuous_re.tendsto _).comp he).const_mul (1 / (4 * Real.pi))
  have hn := ((rieszDualSobolevOperator.continuous.tendsto _).comp ht65).norm.pow 2
  simp only [Function.comp_def] at hn
  have hEq : (fun n => ‖rieszDualSobolevOperator
        (CompactSchwartzTest.toLp (6 / 5) (φ n))‖ ^ 2) =
      (fun n => (1 / (4 * Real.pi)) * (coulombQuadraticPairing (φ n).val).re) :=
    funext (fun n => norm_rieszDual_realTest_sq_coulomb (φ n) (hreal n))
  rw [hEq] at hn
  exact tendsto_nhds_unique hn heR

/-- The same identity in ordinary real spatial integrals. -/
theorem norm_rieszDual_density_sq_integral
    {ρ : Spatial.EuclideanSpace3 → ℝ}
    (h1 : MemLp ρ 1 volume) (h3 : MemLp ρ 3 volume) :
    ‖rieszDualSobolevOperator
        ((memLp_sixFifths_of_one_three h1 h3).ofReal (K := ℂ)
          |>.toLp (fun x => (ρ x : ℂ)))‖ ^ 2 =
      (1 / (4 * Real.pi)) * ∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y := by
  rw [norm_rieszDual_density_sq_coulomb h1 h3, coulombQuadraticPairing_ofReal_re h1 h3]

end Spatial.Analysis
