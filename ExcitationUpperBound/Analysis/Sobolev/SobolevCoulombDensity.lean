import ExcitationUpperBound.Analysis.Riesz.RieszDensityCoulombIdentity
import ExcitationUpperBound.Analysis.Sobolev.SobolevSixEmbedding

/-! The actual squared-modulus density of the original H¹ representative. -/
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace Spatial.Analysis

private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

def sobolevCoulombDensity (g : SobolevWeakSpace 1) (x : Spatial.EuclideanSpace3) : ℝ :=
  ‖g.val (SobolevMultiIndex.zero 1) x‖ ^ 2

lemma sobolevCoulombDensity_nonneg (g : SobolevWeakSpace 1) (x : Spatial.EuclideanSpace3) :
    0 ≤ sobolevCoulombDensity g x := sq_nonneg _

theorem sobolevCoulombDensity_memLp_one (g : SobolevWeakSpace 1) :
    MemLp (sobolevCoulombDensity g) 1 volume := by
  change MemLp (fun x => ‖g.val (SobolevMultiIndex.zero 1) x‖ ^ (2 : ℕ)) 1 volume
  have h := (Lp.memLp (g.val (SobolevMultiIndex.zero 1))).norm_rpow
    (by norm_num) (by norm_num)
  simpa [Real.rpow_ofNat] using h

theorem sobolevCoulombDensity_memLp_three (g : SobolevWeakSpace 1) :
    MemLp (sobolevCoulombDensity g) 3 volume := by
  change MemLp (fun x => ‖g.val (SobolevMultiIndex.zero 1) x‖ ^ (2 : ℕ)) 3 volume
  have h := (sobolev_memLp_six g).norm_rpow_div 2
  have hp : (6 / 2 : ℝ≥0∞) = 3 := by
    have hc : ((6 / 2 : ℝ≥0) : ℝ≥0∞) = (6 / 2 : ℝ≥0∞) := by
      rw [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0)]
      norm_num
    rw [← hc]
    have hn : (6 / 2 : ℝ≥0) = 3 := by
      norm_num
    rw [hn]
    norm_num
  rw [hp] at h
  simpa [Real.rpow_ofNat] using h

theorem sobolevCoulombDensity_memLp_sixFifths (g : SobolevWeakSpace 1) :
    MemLp (sobolevCoulombDensity g) (6 / 5) volume :=
  memLp_sixFifths_of_one_three (sobolevCoulombDensity_memLp_one g)
    (sobolevCoulombDensity_memLp_three g)

/-- The Coulomb norm identity for the actual H¹ density. -/
theorem norm_rieszDual_sobolevDensity_sq_coulomb (g : SobolevWeakSpace 1) :
    ‖rieszDualSobolevOperator
        ((sobolevCoulombDensity_memLp_sixFifths g).ofReal (K := ℂ)
          |>.toLp (fun x => (sobolevCoulombDensity g x : ℂ)))‖ ^ 2 =
      (1 / (4 * Real.pi)) *
        (coulombQuadraticPairing (fun x => (sobolevCoulombDensity g x : ℂ))).re :=
  norm_rieszDual_density_sq_coulomb (sobolevCoulombDensity_memLp_one g)
    (sobolevCoulombDensity_memLp_three g)

theorem norm_rieszDual_sobolevDensity_sq_integral (g : SobolevWeakSpace 1) :
    ‖rieszDualSobolevOperator
        ((sobolevCoulombDensity_memLp_sixFifths g).ofReal (K := ℂ)
          |>.toLp (fun x => (sobolevCoulombDensity g x : ℂ)))‖ ^ 2 =
      (1 / (4 * Real.pi)) * ∫ x, sobolevCoulombDensity g x *
        ∫ y, ‖x - y‖⁻¹ * sobolevCoulombDensity g y :=
  norm_rieszDual_density_sq_integral (sobolevCoulombDensity_memLp_one g)
    (sobolevCoulombDensity_memLp_three g)

end Spatial.Analysis
