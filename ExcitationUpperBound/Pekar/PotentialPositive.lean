import ExcitationUpperBound.Pekar.EulerPotential
import ExcitationUpperBound.Pekar.AttractionPositive

/-! Positivity of the actual Euler potential and its actual L² source,
using only the already verified Coulomb positivity theorem. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

lemma sobolevCoulombDensity_not_ae_zero_of_mass_one (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1) :
    ¬ sobolevCoulombDensity u =ᵐ[volume] 0 := by
  intro hz
  have hu : u.val (SobolevMultiIndex.zero 1) = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [hz] with x hx
    have hn : ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ 2 = 0 := hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  norm_num [hu] at hmass

/-- Every normalized electron has an everywhere strictly positive real Euler
potential, independently of any Euler or minimizer assumption. -/
theorem pekarCoulombPotential_re_pos (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (x : Spatial.EuclideanSpace3) : 0 < (pekarCoulombPotential u x).re := by
  have hp := coulombPotential_ofReal_re_pos (sobolevCoulombDensity_memLp_one u)
    (sobolevCoulombDensity_memLp_three u)
    (Eventually.of_forall (sobolevCoulombDensity_nonneg u))
    (sobolevCoulombDensity_not_ae_zero_of_mass_one u hmass) x
  rw [coulombPotential_ofReal, Complex.ofReal_re] at hp
  rw [pekarCoulombPotential_eq_ofReal, Complex.ofReal_re]
  exact mul_pos (by positivity) hp

lemma pekarPotentialElectron_re_memLp (u : SobolevWeakSpace 1) :
    MemLp (fun x => (pekarPotentialElectron u x).re) 2 volume :=
  (Lp.memLp (pekarPotentialElectron u)).re

/-- The genuine L² source U_u u is real, nonnegative and nonzero for an
actual AE-real nonnegative normalized electron. -/
theorem pekarPotentialElectron_real_nonneg_nonzero (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (hreal : ∀ᵐ x ∂volume, (u.val (SobolevMultiIndex.zero 1) x).im = 0)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) :
    (∀ᵐ x ∂volume, (pekarPotentialElectron u x).im = 0) ∧
      (∀ᵐ x ∂volume, 0 ≤ (pekarPotentialElectron u x).re) ∧
      pekarPotentialElectron u ≠ 0 ∧
      ¬ (fun x => (pekarPotentialElectron u x).re) =ᵐ[volume] 0 := by
  have hrep := pekarPotentialMul_ae u (u.val (SobolevMultiIndex.zero 1))
  have hfi : ∀ᵐ x ∂volume, (pekarPotentialElectron u x).im = 0 := by
    filter_upwards [hrep, hreal] with x hx hr
    change pekarPotentialElectron u x = pekarCoulombPotential u x *
      u.val (SobolevMultiIndex.zero 1) x at hx
    rw [hx, Complex.mul_im, pekarCoulombPotential_im, hr, mul_zero, zero_mul, add_zero]
  have hfp : ∀ᵐ x ∂volume, 0 ≤ (pekarPotentialElectron u x).re := by
    filter_upwards [hrep, hpos] with x hx hp
    change pekarPotentialElectron u x = pekarCoulombPotential u x *
      u.val (SobolevMultiIndex.zero 1) x at hx
    rw [hx, Complex.mul_re, pekarCoulombPotential_im, zero_mul, sub_zero]
    exact mul_nonneg (pekarCoulombPotential_re_pos u hmass x).le hp
  have hfne : pekarPotentialElectron u ≠ 0 := by
    intro hfzero
    have hu : u.val (SobolevMultiIndex.zero 1) = 0 := by
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      have hzero := Lp.eq_zero_iff_ae_eq_zero.mp hfzero
      filter_upwards [hrep, hzero] with x hp hz
      change pekarPotentialElectron u x = pekarCoulombPotential u x *
        u.val (SobolevMultiIndex.zero 1) x at hp
      have hprod : pekarCoulombPotential u x * u.val (SobolevMultiIndex.zero 1) x = 0 :=
        hp.symm.trans hz
      have hUne : pekarCoulombPotential u x ≠ 0 := by
        intro h
        have ht := pekarCoulombPotential_re_pos u hmass x
        rw [h] at ht
        exact (lt_irrefl 0) ht
      exact (mul_eq_zero.mp hprod).resolve_left hUne
    norm_num [hu] at hmass
  refine ⟨hfi, hfp, hfne, ?_⟩
  intro hre
  apply hfne
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hre, hfi] with x hr hi
  apply Complex.ext <;> assumption

end Spatial.Analysis
