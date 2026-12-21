import ExcitationUpperBound.Pekar.Functional.Functional
import ExcitationUpperBound.Analysis.Sobolev.SobolevCrossDensity
import ExcitationUpperBound.Analysis.Potential.CoulombPotentialDecay
import ExcitationUpperBound.Analysis.Potential.CoulombPotentialPositivity

/-! The actual Euler potential U_u and its genuine L² product with the
electron, with the exact source first-variation coefficient. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace
namespace Spatial.Analysis

def pekarCoulombPotential (u : SobolevWeakSpace 1) (x : Spatial.EuclideanSpace3) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * coulombPotential (fun y => (sobolevCoulombDensity u y : ℂ)) x

lemma pekarCoulombPotential_eq_ofReal (u : SobolevWeakSpace 1) (x : Spatial.EuclideanSpace3) :
    pekarCoulombPotential u x =
      (((1 / (2 * Real.pi)) * ∫ y, ‖x - y‖⁻¹ * sobolevCoulombDensity u y : ℝ) : ℂ) := by
  unfold pekarCoulombPotential
  rw [coulombPotential_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

lemma pekarCoulombPotential_im (u : SobolevWeakSpace 1) (x : Spatial.EuclideanSpace3) :
    (pekarCoulombPotential u x).im = 0 := by
  rw [pekarCoulombPotential_eq_ofReal]
  rfl

lemma pekarCoulombPotential_continuous (u : SobolevWeakSpace 1) :
    Continuous (pekarCoulombPotential u) :=
  (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ) (1 / (2 * Real.pi) : ℂ)).continuous.comp
    (coulombPotential_continuous_vanishes
      (sobolevCoulombDensity_memLp_one u).ofReal
      (sobolevCoulombDensity_memLp_three u).ofReal).1

lemma pekarCoulombPotential_memLp_top (u : SobolevWeakSpace 1) :
    MemLp (pekarCoulombPotential u) ∞ volume := by
  have hC : MemLp (coulombPotential (fun y => (sobolevCoulombDensity u y : ℂ))) ∞
      (volume : Measure Spatial.EuclideanSpace3) := coulombPotential_memLp_top
    (sobolevCoulombDensity_memLp_one u).ofReal
    (sobolevCoulombDensity_memLp_three u).ofReal
  have h := hC.const_smul (1 / (2 * Real.pi) : ℂ)
  change MemLp (fun x : Spatial.EuclideanSpace3 => (1 / (2 * Real.pi) : ℂ) *
    coulombPotential (fun y => (sobolevCoulombDensity u y : ℂ)) x) ∞
      (volume : Measure Spatial.EuclideanSpace3) at h
  change MemLp (fun x => (1 / (2 * Real.pi) : ℂ) *
    coulombPotential (fun y => (sobolevCoulombDensity u y : ℂ)) x) ∞ volume
  exact h

lemma pekarPotentialMul_memLp (u : SobolevWeakSpace 1) (h : Spatial.OnePhonon) :
    MemLp (fun x => pekarCoulombPotential u x * h x) 2 volume :=
  (pekarCoulombPotential_memLp_top u).mul (Lp.memLp h)

def pekarPotentialMul (u : SobolevWeakSpace 1) (h : Spatial.OnePhonon) : Spatial.OnePhonon :=
  (pekarPotentialMul_memLp u h).toLp (fun x => pekarCoulombPotential u x * h x)

lemma pekarPotentialMul_ae (u : SobolevWeakSpace 1) (h : Spatial.OnePhonon) :
    pekarPotentialMul u h =ᵐ[volume] (fun x => pekarCoulombPotential u x * h x) :=
  (pekarPotentialMul_memLp u h).coeFn_toLp

def pekarPotentialElectron (u : SobolevWeakSpace 1) : Spatial.OnePhonon :=
  pekarPotentialMul u (u.val (SobolevMultiIndex.zero 1))

private lemma re_inner_pekarPotentialElectron (u h : SobolevWeakSpace 1) :
    (⟪pekarPotentialElectron u, h.val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
      (1 / (2 * Real.pi)) * realCoulombPairing (sobolevCrossDensity u h) (sobolevCoulombDensity u) := by
  have he := Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ)
    (pekarPotentialElectron u) (h.val (SobolevMultiIndex.zero 1)))
  change (∫ x, (⟪pekarPotentialElectron u x, h.val (SobolevMultiIndex.zero 1) x⟫_ℂ).re) =
    (∫ x, ⟪pekarPotentialElectron u x, h.val (SobolevMultiIndex.zero 1) x⟫_ℂ).re at he
  rw [L2.inner_def, ← he]
  calc
    _ = ∫ x, (1 / (2 * Real.pi)) * (sobolevCrossDensity u h x *
        ∫ y, ‖x - y‖⁻¹ * sobolevCoulombDensity u y) := by
      apply integral_congr_ae
      filter_upwards [pekarPotentialMul_ae u (u.val (SobolevMultiIndex.zero 1))] with x hx
      change pekarPotentialElectron u x = pekarCoulombPotential u x *
        u.val (SobolevMultiIndex.zero 1) x at hx
      change (⟪pekarPotentialElectron u x, h.val (SobolevMultiIndex.zero 1) x⟫_ℂ).re =
        (1 / (2 * Real.pi)) * (sobolevCrossDensity u h x *
          ∫ y, ‖x - y‖⁻¹ * sobolevCoulombDensity u y)
      rw [hx, RCLike.inner_apply', pekarCoulombPotential_eq_ofReal]
      change (star (((((1 / (2 * Real.pi)) *
        ∫ y, ‖x - y‖⁻¹ * sobolevCoulombDensity u y : ℝ) : ℂ) *
          u.val (SobolevMultiIndex.zero 1) x)) * h.val (SobolevMultiIndex.zero 1) x).re =
        (1 / (2 * Real.pi)) *
          ((star (u.val (SobolevMultiIndex.zero 1) x) * h.val (SobolevMultiIndex.zero 1) x).re *
            ∫ y, ‖x - y‖⁻¹ * sobolevCoulombDensity u y)
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    _ = _ := integral_const_mul _ _

/-- The exact interaction variation pairing, with U_u=(2π)⁻¹ Cρ_u. -/
theorem pekarEulerPotential_pairing (u h : SobolevWeakSpace 1) :
    2 * (⟪pekarDensityField u, sobolevCrossDensityField u h⟫_ℂ).re =
      (⟪pekarPotentialElectron u, h.val (SobolevMultiIndex.zero 1)⟫_ℂ).re := by
  have hp := re_inner_rieszRealDensityValue
    (sobolevCoulombDensity_memLp_one u) (sobolevCoulombDensity_memLp_three u)
    (sobolevCrossDensity_memLp_one u h) (sobolevCrossDensity_memLp_three u h)
  change (⟪pekarDensityField u, sobolevCrossDensityField u h⟫_ℂ).re =
    (1 / (4 * Real.pi)) * realCoulombPairing (sobolevCoulombDensity u) (sobolevCrossDensity u h) at hp
  rw [realCoulombPairing_symm (sobolevCoulombDensity_memLp_one u)
    (sobolevCoulombDensity_memLp_three u) (sobolevCrossDensity_memLp_one u h)
    (sobolevCrossDensity_memLp_three u h)] at hp
  rw [hp, re_inner_pekarPotentialElectron]
  field_simp [Real.pi_ne_zero]
  <;> ring

end Spatial.Analysis
