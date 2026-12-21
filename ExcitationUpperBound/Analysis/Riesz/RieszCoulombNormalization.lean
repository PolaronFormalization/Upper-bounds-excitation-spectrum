import ExcitationUpperBound.Analysis.Riesz.RieszRealTestSquare
import ExcitationUpperBound.Analysis.Riesz.RieszTestCompatibility
import ExcitationUpperBound.Analysis.Potential.CoulombEnergyContinuity
import ExcitationUpperBound.Analysis.Potential.CoulombPotentialPositivity

/-! The source's factor 1/(4π) in the signed test Coulomb identity, expressed
using the already defined actual Coulomb potential and actual Riesz operators. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Spatial.Analysis
private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

lemma rieszKernelTwo_eq_coulombKernel (x : Spatial.EuclideanSpace3) :
    rieszKernelTwo x = (1 / (4 * Real.pi)) * ‖x‖⁻¹ := by
  simp only [rieszKernelTwo, one_div, mul_inv_rev]
  exact mul_comm _ _

theorem coulombQuadraticPairing_ofReal_re {ρ : Spatial.EuclideanSpace3 → ℝ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    (coulombQuadraticPairing (fun x => (ρ x : ℂ))).re =
      ∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y := by
  have hC₁ : MemLp (fun x => (ρ x : ℂ)) 1 volume := h₁.ofReal
  have hC₃ : MemLp (fun x => (ρ x : ℂ)) 3 volume := h₃.ofReal
  have hi : Integrable (fun x => star (ρ x : ℂ) *
      coulombPotential (fun y => (ρ y : ℂ)) x) volume :=
    hC₁.star.integrable_mul (coulombPotential_memLp_top hC₁ hC₃)
  have he := Complex.reCLM.integral_comp_comm hi
  change (∫ x, (star (ρ x : ℂ) * coulombPotential (fun y => (ρ y : ℂ)) x).re) =
    (coulombQuadraticPairing (fun x => (ρ x : ℂ))).re at he
  rw [← he]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change (star (ρ x : ℂ) * coulombPotential (fun y => (ρ y : ℂ)) x).re =
    ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y
  rw [coulombPotential_ofReal]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem integral_rieszKernelTwo_realTest (φ : CompactSchwartzTest)
    (hreal : ∀ x, (φ.val x).im = 0) :
    (∫ q : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3,
      (φ.val q.1).re * (φ.val q.2).re * rieszKernelTwo (q.1 - q.2)) =
        (1 / (4 * Real.pi)) * (coulombQuadraticPairing φ.val).re := by
  let ρ := fun x : Spatial.EuclideanSpace3 => (φ.val x).re
  have h₁ : MemLp ρ 1 volume :=
    (φ.val.memLp 1 volume).continuousLinearMap_comp Complex.reCLM
  have h₃ : MemLp ρ 3 volume :=
    (φ.val.memLp 3 volume).continuousLinearMap_comp Complex.reCLM
  have hφ : (fun x => (ρ x : ℂ)) = (φ.val : Spatial.EuclideanSpace3 → ℂ) := by
    funext x
    apply Complex.ext <;> simp [ρ, hreal]
  have hEnergy := coulombQuadraticPairing_ofReal_re h₁ h₃
  rw [hφ] at hEnergy
  have hi := (rieszRealTest_square_pairing φ hreal).1
  rw [Measure.volume_eq_prod Spatial.EuclideanSpace3 Spatial.EuclideanSpace3,
    integral_prod _ hi]
  calc
    _ = ∫ x, (1 / (4 * Real.pi)) *
        (ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      calc
        _ = ∫ y, ((1 / (4 * Real.pi)) * ρ x) * (‖x - y‖⁻¹ * ρ y) := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun y => by
            change ρ x * ρ y * rieszKernelTwo (x - y) =
              ((1 / (4 * Real.pi)) * ρ x) * (‖x - y‖⁻¹ * ρ y)
            rw [rieszKernelTwo_eq_coulombKernel]
            ring)
        _ = _ := by rw [integral_const_mul]; ring
    _ = (1 / (4 * Real.pi)) * (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) := integral_const_mul _ _
    _ = _ := congrArg (fun t : ℝ => (1 / (4 * Real.pi)) * t) hEnergy.symm

theorem norm_rieszRealTest_sq_coulomb (φ : CompactSchwartzTest)
    (hreal : ∀ x, (φ.val x).im = 0) :
    ‖rieszTestConvolutionLp φ‖ ^ 2 =
      (1 / (4 * Real.pi)) * (coulombQuadraticPairing φ.val).re :=
  (rieszRealTest_square_pairing φ hreal).2.trans (integral_rieszKernelTwo_realTest φ hreal)

theorem norm_rieszDual_realTest_sq_coulomb (φ : CompactSchwartzTest)
    (hreal : ∀ x, (φ.val x).im = 0) :
    ‖rieszDualSobolevOperator (CompactSchwartzTest.toLp (6 / 5) φ)‖ ^ 2 =
      (1 / (4 * Real.pi)) * (coulombQuadraticPairing φ.val).re := by
  rw [rieszDualSobolevOperator_test]
  exact norm_rieszRealTest_sq_coulomb φ hreal

end Spatial.Analysis
