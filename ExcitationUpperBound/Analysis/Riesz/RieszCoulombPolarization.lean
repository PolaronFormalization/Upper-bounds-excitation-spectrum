import ExcitationUpperBound.Analysis.Riesz.RieszDensityCoulombIdentity
import ExcitationUpperBound.Analysis.Potential.CoulombPairingSymmetry

/-! Polarization of the actual real-density Coulomb identity. Every outer
integral is justified by the proved absolute double-integral bound. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace
namespace Spatial.Analysis
private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

def realCoulombPairing (ρ σ : Spatial.EuclideanSpace3 → ℝ) : ℝ :=
  ∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * σ y

lemma integrable_realCoulombPairing_outer {ρ σ : Spatial.EuclideanSpace3 → ℝ}
    (hρ : MemLp ρ 1 volume) (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume) :
    Integrable (fun x => ρ x * ∫ y, ‖x - y‖⁻¹ * σ y) volume := by
  have h := (integrable_real_coulombPairing hρ hσ₁ hσ₃).integral_prod_left
  simpa only [integral_const_mul] using h

lemma realCoulombPairing_symm {ρ σ : Spatial.EuclideanSpace3 → ℝ}
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume) :
    realCoulombPairing ρ σ = realCoulombPairing σ ρ :=
  real_coulombPairing_symmetric hρ₁ hρ₃ hσ₁ hσ₃

lemma realCoulombPairing_add_left {ρ σ τ : Spatial.EuclideanSpace3 → ℝ}
    (hρ : MemLp ρ 1 volume) (hσ : MemLp σ 1 volume)
    (hτ₁ : MemLp τ 1 volume) (hτ₃ : MemLp τ 3 volume) :
    realCoulombPairing (ρ + σ) τ = realCoulombPairing ρ τ + realCoulombPairing σ τ := by
  unfold realCoulombPairing
  simp only [Pi.add_apply, add_mul]
  exact integral_add (integrable_realCoulombPairing_outer hρ hτ₁ hτ₃)
    (integrable_realCoulombPairing_outer hσ hτ₁ hτ₃)

lemma realCoulombPairing_add_right {ρ σ τ : Spatial.EuclideanSpace3 → ℝ}
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume)
    (hτ₁ : MemLp τ 1 volume) (hτ₃ : MemLp τ 3 volume) :
    realCoulombPairing ρ (σ + τ) = realCoulombPairing ρ σ + realCoulombPairing ρ τ := by
  rw [realCoulombPairing_symm hρ₁ hρ₃ (hσ₁.add hτ₁) (hσ₃.add hτ₃),
    realCoulombPairing_add_left hσ₁ hτ₁ hρ₁ hρ₃,
    realCoulombPairing_symm hσ₁ hσ₃ hρ₁ hρ₃,
    realCoulombPairing_symm hτ₁ hτ₃ hρ₁ hρ₃]

lemma realCoulombPairing_diagonal_add {ρ σ : Spatial.EuclideanSpace3 → ℝ}
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume) :
    realCoulombPairing (ρ + σ) (ρ + σ) = realCoulombPairing ρ ρ +
      realCoulombPairing σ σ + 2 * realCoulombPairing ρ σ := by
  rw [realCoulombPairing_add_left hρ₁ hσ₁ (hρ₁.add hσ₁) (hρ₃.add hσ₃),
    realCoulombPairing_add_right hρ₁ hρ₃ hρ₁ hρ₃ hσ₁ hσ₃,
    realCoulombPairing_add_right hσ₁ hσ₃ hρ₁ hρ₃ hσ₁ hσ₃,
    realCoulombPairing_symm hσ₁ hσ₃ hρ₁ hρ₃]
  ring

/-- Evaluation of the existing dual Riesz map at the actual class of a real density. -/
def rieszRealDensityValue (ρ : Spatial.EuclideanSpace3 → ℝ)
    (h1 : MemLp ρ 1 volume) (h3 : MemLp ρ 3 volume) : Spatial.OnePhonon :=
  rieszDualSobolevOperator ((memLp_sixFifths_of_one_three h1 h3).ofReal (K := ℂ)
    |>.toLp (fun x => (ρ x : ℂ)))

lemma rieszRealDensityValue_norm_sq (ρ : Spatial.EuclideanSpace3 → ℝ)
    (h1 : MemLp ρ 1 volume) (h3 : MemLp ρ 3 volume) :
    ‖rieszRealDensityValue ρ h1 h3‖ ^ 2 = (1 / (4 * Real.pi)) * realCoulombPairing ρ ρ :=
  norm_rieszDual_density_sq_integral h1 h3

lemma rieszRealDensityValue_add {ρ σ : Spatial.EuclideanSpace3 → ℝ}
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume) :
    rieszRealDensityValue (ρ + σ) (hρ₁.add hσ₁) (hρ₃.add hσ₃) =
      rieszRealDensityValue ρ hρ₁ hρ₃ + rieszRealDensityValue σ hσ₁ hσ₃ := by
  let hA := (memLp_sixFifths_of_one_three hρ₁ hρ₃).ofReal (K := ℂ)
  let hB := (memLp_sixFifths_of_one_three hσ₁ hσ₃).ofReal (K := ℂ)
  let hS := (memLp_sixFifths_of_one_three (hρ₁.add hσ₁) (hρ₃.add hσ₃)).ofReal (K := ℂ)
  have he : hS.toLp (fun x => ((ρ + σ) x : ℂ)) =
      hA.toLp (fun x => (ρ x : ℂ)) + hB.toLp (fun x => (σ x : ℂ)) := by
    apply Lp.ext
    filter_upwards [hS.coeFn_toLp, hA.coeFn_toLp, hB.coeFn_toLp,
      Lp.coeFn_add (hA.toLp (fun x => (ρ x : ℂ)))
        (hB.toLp (fun x => (σ x : ℂ)))] with x hs hρ hσ ha
    simp only [Pi.add_apply] at ha
    calc
      _ = ((ρ + σ) x : ℂ) := hs
      _ = (ρ x : ℂ) + (σ x : ℂ) := by simp only [Pi.add_apply, Complex.ofReal_add]
      _ = _ := (congrArg₂ (fun a b : ℂ => a + b) hρ hσ).symm
      _ = _ := ha.symm
  change rieszDualSobolevOperator (hS.toLp (fun x => ((ρ + σ) x : ℂ))) =
    rieszDualSobolevOperator (hA.toLp (fun x => (ρ x : ℂ))) +
      rieszDualSobolevOperator (hB.toLp (fun x => (σ x : ℂ)))
  rw [he, map_add]

/-- The real part of the genuine complex Hilbert pairing is exactly the
ordinary real Coulomb cross pairing, with the source normalization. -/
theorem re_inner_rieszRealDensityValue {ρ σ : Spatial.EuclideanSpace3 → ℝ}
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume) :
    (⟪rieszRealDensityValue ρ hρ₁ hρ₃, rieszRealDensityValue σ hσ₁ hσ₃⟫_ℂ).re =
      (1 / (4 * Real.pi)) * realCoulombPairing ρ σ := by
  have hp := rieszRealDensityValue_norm_sq (ρ + σ) (hρ₁.add hσ₁) (hρ₃.add hσ₃)
  rw [rieszRealDensityValue_add hρ₁ hρ₃ hσ₁ hσ₃,
    norm_add_sq (𝕜 := ℂ), realCoulombPairing_diagonal_add hρ₁ hρ₃ hσ₁ hσ₃] at hp
  have hρ := rieszRealDensityValue_norm_sq ρ hρ₁ hρ₃
  have hσ := rieszRealDensityValue_norm_sq σ hσ₁ hσ₃
  change ‖rieszRealDensityValue ρ hρ₁ hρ₃‖ ^ 2 +
      2 * (⟪rieszRealDensityValue ρ hρ₁ hρ₃, rieszRealDensityValue σ hσ₁ hσ₃⟫_ℂ).re +
      ‖rieszRealDensityValue σ hσ₁ hσ₃‖ ^ 2 =
    (1 / (4 * Real.pi)) * (realCoulombPairing ρ ρ + realCoulombPairing σ σ +
      2 * realCoulombPairing ρ σ) at hp
  nlinarith [hρ, hσ]

end Spatial.Analysis
