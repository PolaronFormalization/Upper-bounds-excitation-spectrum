import ExcitationUpperBound.Trial.SelectedKernelFreezing
import ExcitationUpperBound.Analysis.ScaledGaussianEnvelopes

/-! At the matched cutoff L=α, the actual translation errors gain any
power strictly below α⁻¹ᐟ² while retaining a fixed Gaussian. -/

noncomputable section
namespace Spatial
open Analysis

def pekarWeylFreezingCoefficient (C D q : ℝ) : ℝ :=
  C^q*(2*D)^(1-q)+pekarPhaseCubicConstant*Real.sqrt (2*landauPekarMass)*D

theorem pekarWeylFreezingCoefficient_nonneg {C D : ℝ} (hC : 0≤C) (hD : 0≤D) (q : ℝ) :
    0≤pekarWeylFreezingCoefficient C D q := by
  unfold pekarWeylFreezingCoefficient
  positivity [pekarPhaseCubicConstant_nonneg]

theorem pekarWeylFreezingBound_matched_scale {c C D p q t α : ℝ}
    (hc : 0≤c) (hC : 0≤C) (hD : 0≤D) (hp : 0≤p) (hp1 : p≤1)
    (hq : 0≤q) (hq1 : q≤1) (ht : t≤p*q) (hα : 1≤α)
    (P y : Spatial.EuclideanSpace3) (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α)
    (hy : ‖y‖≤1) :
    pekarWeylFreezingBound c C D p q α α P y≤
      pekarWeylFreezingCoefficient C D q*α^(-t/2)*(1+α*‖y‖)^3*
        Real.exp (-(c*(1-q))*α^2*‖y‖^2) := by
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have hpq : 0≤p*q := mul_nonneg hp hq
  have hpq1 : p*q≤1 := (mul_le_mul hp1 hq1 hq zero_le_one).trans_eq (one_mul _)
  have hmin : min (‖y‖^2) 1=‖y‖^2 := min_eq_left (by nlinarith [norm_nonneg y])
  let x := α*‖y‖
  let E := Real.exp (-(c*(1-q))*α^2*‖y‖^2)
  have hx : 0≤x := mul_nonneg hα0.le (norm_nonneg _)
  have ha : α^(-(p*q)/2)≤α^(-t/2) := Real.rpow_le_rpow_of_exponent_le hα (by linarith)
  have hpow : (Real.sqrt α*‖y‖)^(p*q)≤α^(-t/2)*(1+x)^3 := by
    apply (sqrt_scaled_rpow_bound hα0 (norm_nonneg _) hpq hpq1).trans
    exact mul_le_mul ha (by
      simpa only [pow_one] using (pow_le_pow_right₀ (by linarith : 1≤1+x) (show 1≤3 by omega)))
      (by positivity) (Real.rpow_nonneg hα0.le _)
  have hpoly : (1+x)≤(1+x)^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by linarith : 1≤1+x) (show 1≤3 by omega))
  have hinterp : (C*(Real.sqrt α*‖y‖)^p)^q*
      (2*D*Real.exp (-c*α^2*‖y‖^2))^(1-q)≤
      (C^q*(2*D)^(1-q))*α^(-t/2)*(1+x)^3*E := by
    rw [Real.mul_rpow hC (Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) _),
      ← Real.rpow_mul (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      Real.mul_rpow (mul_nonneg (by norm_num) hD) (Real.exp_pos _).le,← Real.exp_mul]
    have he : (-c*α^2*‖y‖^2)*(1-q)=-(c*(1-q))*α^2*‖y‖^2 := by ring
    rw [he]
    convert! (mul_le_mul_of_nonneg_left hpow
      (show 0≤C^q*(2*D)^(1-q)*E by positivity)) using 1 <;> dsimp only [E] <;> ring
  have hphasepower : α*‖y‖^3≤α^(-t/2)*(1+x)^3 := by
    have ha2 : α⁻¹^2≤α^(-t/2) := by
      rw [show α⁻¹^2=α^(-2:ℝ) by rw [Real.rpow_neg hα0.le,Real.rpow_two,inv_pow]]
      exact Real.rpow_le_rpow_of_exponent_le hα (by linarith)
    have h := mul_le_mul ha2 (radial_power_le_shifted_power hx (k:=3) (m:=3) le_rfl)
      (pow_nonneg hx 3) (Real.rpow_nonneg hα0.le _)
    apply le_of_eq_of_le _ h
    dsimp only [x]
    field_simp
  have hrate : Real.exp (-c*α^2*‖y‖^2)≤E :=
    gaussian_rate_mono (by nlinarith [mul_nonneg hc hq])
  have hphase : pekarPhaseCubicConstant*‖P‖*‖y‖^3*D*Real.exp (-c*α^2*‖y‖^2)≤
      (pekarPhaseCubicConstant*Real.sqrt (2*landauPekarMass)*D)*
        α^(-t/2)*(1+x)^3*E := by
    have hpP := mul_le_mul_of_nonneg_left hP
      (show 0≤pekarPhaseCubicConstant*‖y‖^3*D by positivity [pekarPhaseCubicConstant_nonneg])
    have hh := mul_le_mul_of_nonneg_left hphasepower
      (show 0≤pekarPhaseCubicConstant*Real.sqrt (2*landauPekarMass)*D by
        positivity [pekarPhaseCubicConstant_nonneg])
    have hcoef : pekarPhaseCubicConstant*‖P‖*‖y‖^3*D≤
        (pekarPhaseCubicConstant*Real.sqrt (2*landauPekarMass)*D)*α^(-t/2)*(1+x)^3 := by
      nlinarith only [hpP,hh]
    exact mul_le_mul hcoef hrate (Real.exp_pos _).le (by positivity [pekarPhaseCubicConstant_nonneg])
  unfold pekarWeylFreezingBound
  rw [hmin]
  exact (add_le_add hinterp hphase).trans_eq (by
    dsimp only [pekarWeylFreezingCoefficient,x,E]
    ring)

theorem pekarWeylFreezingBound_density_scale {c C D p q t α e : ℝ}
    (hc : 0≤c) (hC : 0≤C) (hD : 0≤D) (hp : 0≤p) (hp1 : p≤1)
    (hq : 0≤q) (hq1 : q≤1) (ht : t≤p*q) (hα : 1≤α)
    (he : e≤c*(1-q)) (k : ℕ) (hk : k≤3)
    (P y : Spatial.EuclideanSpace3) (hP : ‖P‖≤Real.sqrt (2*landauPekarMass)*α)
    (hy : ‖y‖≤1) :
    α⁻¹^2*(α*‖y‖)^k*pekarWeylFreezingBound c C D p q α α P y≤
      pekarWeylFreezingCoefficient C D q*α^(-2-t/2)*scaledGaussianEnvelope 6 e α y := by
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have hx : 0≤α*‖y‖ := mul_nonneg hα0.le (norm_nonneg _)
  have hcoef : 0≤pekarWeylFreezingCoefficient C D q := pekarWeylFreezingCoefficient_nonneg hC hD q
  have h := mul_le_mul_of_nonneg_left
    (pekarWeylFreezingBound_matched_scale hc hC hD hp hp1 hq hq1 ht hα P y hP hy)
    (show 0≤α⁻¹^2*(α*‖y‖)^k by positivity)
  have hrad : (α*‖y‖)^k*(1+α*‖y‖)^3≤(1+α*‖y‖)^6 := by
    calc
      _ ≤ (1+α*‖y‖)^k*(1+α*‖y‖)^3 :=
        mul_le_mul_of_nonneg_right (radial_power_le_shifted_power hx le_rfl) (by positivity)
      _ = (1+α*‖y‖)^(k+3) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hsmall := mul_le_mul hrad (gaussian_rate_mono (α:=α) (r:=‖y‖) he)
    (Real.exp_pos _).le (by positivity)
  have hh := mul_le_mul_of_nonneg_left hsmall
    (show 0≤pekarWeylFreezingCoefficient C D q*α^(-2-t/2) by positivity)
  apply h.trans
  convert! hh using 1
  · rw [show -2-t/2=-2+(-t/2) by ring,← inverse_square_mul_rpow hα0]
    ring

end Spatial
