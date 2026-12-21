import ExcitationUpperBound.Pekar.UnitChoquardRadialEquation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Genuine radial exponential endpoint control for the same unit-Choquard
profile. The constants and negative derivative come from the original
centered minimizer, not an added profile assumption. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace Spatial.Analysis

lemma pekarUnitChoquardRadialProfile_eq_scaled (r : ℝ) :
    pekarUnitChoquardRadialProfile r = pekarUnitChoquardAmplitude *
      pekarRadialElectronProfile pekarCenteredRealMinimizer (pekarUnitChoquardScale⁻¹ * r) := by
  unfold pekarUnitChoquardRadialProfile pekarUnitChoquardRepresentative pekarRadialElectronProfile
  rw [pekarCenteredRealMinimizer_barycenter, add_zero, smul_smul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

lemma pekarUnitChoquardRadialProfile_deriv (r : ℝ) :
    deriv pekarUnitChoquardRadialProfile r =
      pekarUnitChoquardAmplitude * pekarUnitChoquardScale⁻¹ *
        deriv (pekarRadialElectronProfile pekarCenteredRealMinimizer) (pekarUnitChoquardScale⁻¹ * r) := by
  have hp := pekarRadialElectronProfile_contDiff pekarCenteredRealMinimizer
    pekarCenteredRealMinimizer_mass pekarCenteredMinimizer_energy
  have hs : HasDerivAt (fun t : ℝ => pekarUnitChoquardScale⁻¹ * t)
      pekarUnitChoquardScale⁻¹ r := by
    have hd := (hasDerivAt_id r).const_mul pekarUnitChoquardScale⁻¹
    simpa only [id_eq, mul_one] using hd
  have hd := ((((hp.differentiable (by simp)) (pekarUnitChoquardScale⁻¹ * r)).hasDerivAt).comp r hs).const_mul
    pekarUnitChoquardAmplitude
  have he : (fun t : ℝ => pekarUnitChoquardAmplitude *
      pekarRadialElectronProfile pekarCenteredRealMinimizer (pekarUnitChoquardScale⁻¹ * t)) =
      pekarUnitChoquardRadialProfile := by
    funext t
    exact (pekarUnitChoquardRadialProfile_eq_scaled t).symm
  change HasDerivAt (fun t : ℝ => pekarUnitChoquardAmplitude *
    pekarRadialElectronProfile pekarCenteredRealMinimizer (pekarUnitChoquardScale⁻¹ * t)) _ r at hd
  rw [he] at hd
  rw [hd.deriv]
  ring

lemma pekarUnitChoquardRadialProfile_deriv_neg {r : ℝ} (hr : 0 < r) :
    deriv pekarUnitChoquardRadialProfile r < 0 := by
  rw [pekarUnitChoquardRadialProfile_deriv]
  exact mul_neg_of_pos_of_neg
    (mul_pos pekarUnitChoquardAmplitude_pos (inv_pos.mpr pekarUnitChoquardScale_pos))
    (pekarRadialElectronProfile_deriv_neg pekarCenteredRealMinimizer
      pekarCenteredRealMinimizer_mass pekarCenteredMinimizer_energy
      pekarCenteredRealMinimizer_nonneg_ae (mul_pos (inv_pos.mpr pekarUnitChoquardScale_pos) hr))

theorem exists_pekarUnitChoquardRadialProfile_exp_bound :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      |pekarUnitChoquardRadialProfile r| ≤ C * Real.exp (-a * r) := by
  let s := pekarUnitChoquardScale
  let a : ℝ := s / 2
  have hs : 0 < s := pekarUnitChoquardScale_pos
  have ha : 0 < a := half_pos hs
  have hal : a < Real.sqrt (-3 * pekarMassEnergy 1) := half_lt_self hs
  obtain ⟨C, hC, hb⟩ := (pekarCenteredRepresentative_exponential_decay ha hal).1 []
  refine ⟨a * s⁻¹, pekarUnitChoquardAmplitude * C,
    mul_pos ha (inv_pos.mpr hs), mul_nonneg pekarUnitChoquardAmplitude_pos.le hC, ?_⟩
  intro r hr
  have hnorm : ‖s⁻¹ • (r • momentumAxis 2)‖ = s⁻¹ * r := by
    rw [smul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hs.le) hr),
      momentumAxis_norm, mul_one]
  have hbound := hb (s⁻¹ • (r • momentumAxis 2))
  change ‖pekarCenteredRepresentative (s⁻¹ • (r • momentumAxis 2))‖ ≤
    C * Real.exp (-a * ‖s⁻¹ • (r • momentumAxis 2)‖) at hbound
  have hRe : |pekarUnitChoquardRadialProfile r| ≤
      ‖pekarUnitChoquardRepresentative (r • momentumAxis 2)‖ :=
    Complex.abs_re_le_norm _
  change |pekarUnitChoquardRadialProfile r| ≤
    (pekarUnitChoquardAmplitude * C) * Real.exp (-(a * s⁻¹) * r)
  calc
    _ ≤ ‖pekarUnitChoquardRepresentative (r • momentumAxis 2)‖ := hRe
    _ = pekarUnitChoquardAmplitude *
        ‖pekarCenteredRepresentative (s⁻¹ • (r • momentumAxis 2))‖ := by
      rw [pekarUnitChoquardRepresentative, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg pekarUnitChoquardAmplitude_pos.le]
    _ ≤ pekarUnitChoquardAmplitude * (C * Real.exp (-a * (s⁻¹ * r))) := by
      rw [hnorm] at hbound
      exact mul_le_mul_of_nonneg_left hbound pekarUnitChoquardAmplitude_pos.le
    _ = _ := by
      rw [show -a * (s⁻¹ * r) = -(a * s⁻¹) * r by ring]
      ring

/-- Every polynomial square boundary term vanishes at infinity. -/
theorem pekarUnitChoquardRadialProfile_polynomial_sq_tendsto (n : ℕ) :
    Tendsto (fun r : ℝ => r ^ n * pekarUnitChoquardRadialProfile r ^ 2) atTop (𝓝 0) := by
  obtain ⟨a, C, ha, hC, hb⟩ := exists_pekarUnitChoquardRadialProfile_exp_bound
  have ht : Tendsto (fun r : ℝ => C ^ 2 * (r ^ n * Real.exp (-(2 * a) * r))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (2 * a)
      (by positivity)).const_mul (C ^ 2)
    simpa only [Real.rpow_natCast, mul_zero] using h
  apply squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact mul_nonneg (pow_nonneg hr n) (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have hq := hb r hr
    have hsq : pekarUnitChoquardRadialProfile r ^ 2 ≤ C ^ 2 * Real.exp (-(2 * a) * r) := by
      have hs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)).mpr hq
      rw [sq_abs, mul_pow] at hs
      have he : (Real.exp (-a * r)) ^ 2 = Real.exp (-(2 * a) * r) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      simpa only [he] using hs
    calc
      _ ≤ r ^ n * (C ^ 2 * Real.exp (-(2 * a) * r)) :=
        mul_le_mul_of_nonneg_left hsq (pow_nonneg hr n)
      _ = _ := by ring

end Spatial.Analysis
