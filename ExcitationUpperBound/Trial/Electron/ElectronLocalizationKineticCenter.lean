import ExcitationUpperBound.Trial.Electron.ElectronLocalizationDerivatives
import StrongCoupling.Spatial.Fock.Sectors

/-! Exact Fock-valued kinetic center integral, before the outer electron
integration. All scalar integrability and cancellation are derived. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma electronLocalizationCoefficient_sq_integrable (L : ℝ) (hL : 0 < L)
    (x : Spatial.EuclideanSpace3) :
    Integrable (fun y => electronLocalizationCoefficient L y x ^ 2) volume := by
  let e : Spatial.EuclideanSpace3 ≃ₜ Spatial.EuclideanSpace3 :=
    (Homeomorph.subLeft x).trans (Homeomorph.smulOfNeZero L⁻¹ (inv_ne_zero hL.ne'))
  have hs : HasCompactSupport (fun z => electronLocalizationProfile z ^ 2) :=
    electronLocalizationProfile_hasCompactSupport.comp_left (g := fun r : ℝ => r ^ 2) (by norm_num)
  have ht : Integrable (fun y => electronLocalizationProfile (L⁻¹ • (x-y)) ^ 2) volume := by
    exact ((electronLocalizationProfile_contDiff.continuous.pow 2).comp e.continuous).integrable_of_hasCompactSupport
      (hs.comp_homeomorph e)
  simpa only [electronLocalizationCoefficient, mul_pow] using ht.const_mul (dilationAmplitude L ^ 2)

private def localizationDerivativeSquare (L : ℝ) (j : Fin 3)
    (x : Spatial.EuclideanSpace3) : Spatial.EuclideanSpace3 → ℝ :=
  fun y => electronLocalizationCoefficientDerivative L j y x ^ (2 : ℕ)

lemma electronLocalizationCoefficientDerivative_sq_integrable (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    Integrable (localizationDerivativeSquare L j x)
      (volume : Measure Spatial.EuclideanSpace3) := by
  let e : Spatial.EuclideanSpace3 ≃ₜ Spatial.EuclideanSpace3 :=
    (Homeomorph.subLeft x).trans (Homeomorph.smulOfNeZero L⁻¹ (inv_ne_zero hL.ne'))
  have hd : Continuous (fun y : Spatial.EuclideanSpace3 => electronLocalizationCoefficientDerivative L j y x) := by
    exact continuous_const.mul ((electronLocalizationProfileDerivative_continuous j).comp e.continuous)
  have hs : HasCompactSupport (fun y : Spatial.EuclideanSpace3 => electronLocalizationCoefficientDerivative L j y x) := by
    exact ((electronLocalizationProfileDerivative_hasCompactSupport j).comp_homeomorph e).comp_left
      (g := fun r : ℝ => (dilationAmplitude L * L⁻¹) * r) (by ring)
  have hs₂ : HasCompactSupport (fun y : Spatial.EuclideanSpace3 =>
      electronLocalizationCoefficientDerivative L j y x ^ (2 : ℕ)) :=
    hs.comp_left (g := fun r : ℝ => r ^ (2 : ℕ)) (by norm_num)
  exact (hd.pow 2).integrable_of_hasCompactSupport hs₂

lemma electronLocalizationCoefficient_cross_integrable (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    Integrable (fun y => electronLocalizationCoefficient L y x *
      electronLocalizationCoefficientDerivative L j y x) volume := by
  have hp : Integrable (fun z => electronLocalizationProfile z * electronLocalizationProfileDerivative j z) volume :=
    (electronLocalizationProfile_contDiff.continuous.mul
      (electronLocalizationProfileDerivative_continuous j)).integrable_of_hasCompactSupport
        electronLocalizationProfile_hasCompactSupport.mul_right
  let e : Spatial.EuclideanSpace3 ≃ₜ Spatial.EuclideanSpace3 :=
    (Homeomorph.subLeft x).trans (Homeomorph.smulOfNeZero L⁻¹ (inv_ne_zero hL.ne'))
  have hs : HasCompactSupport (fun z => electronLocalizationProfile z * electronLocalizationProfileDerivative j z) :=
    electronLocalizationProfile_hasCompactSupport.mul_right
  have ht₀ : Integrable (fun y => electronLocalizationProfile (L⁻¹ • (x-y)) *
      electronLocalizationProfileDerivative j (L⁻¹ • (x-y))) volume := by
    exact ((electronLocalizationProfile_contDiff.continuous.mul
      (electronLocalizationProfileDerivative_continuous j)).comp e.continuous).integrable_of_hasCompactSupport
      (hs.comp_homeomorph e)
  have ht := ht₀.const_mul (dilationAmplitude L ^ 2 * L⁻¹)
  convert ht using 1
  funext y
  dsimp only [electronLocalizationCoefficient, electronLocalizationCoefficientDerivative]
  ring

private lemma localization_fock_norm_expansion (c d : ℝ) (u v : Spatial.Bosons.BosonicFockSpace) :
    ‖c • v + d • u‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 +
      (c * d) * (2 * (⟪v, u⟫_ℂ).re) + d ^ 2 * ‖u‖ ^ 2 := by
  have hx : (⟪c • v, d • u⟫_ℂ).re = c * d * (⟪v,u⟫_ℂ).re := by
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rw [inner_smul_left, inner_smul_right]
    change (star (c : ℂ) * ((d : ℂ) * ⟪v, u⟫_ℂ)).re = c * d * (⟪v,u⟫_ℂ).re
    have hc : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
    rw [hc]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
    ring
  have hn := norm_add_sq (𝕜 := ℂ) (c • v) (d • u)
  change ‖c • v + d • u‖ ^ 2 = ‖c • v‖ ^ 2 +
    2 * (⟪c • v, d • u⟫_ℂ).re + ‖d • u‖ ^ 2 at hn
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, hx] at hn
  rw [hn]
  ring


/-- The exact kinetic center identity in the original bosonic Fock fiber.
Taking u=Ψ(x), v=∂jΨ(x) gives the integrand of the source IMS formula. -/
theorem electronLocalization_kinetic_center_identity (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) (u v : Spatial.Bosons.BosonicFockSpace) :
    Integrable (fun y => ‖electronLocalizationCoefficient L y x • v +
      electronLocalizationCoefficientDerivative L j y x • u‖ ^ 2) volume ∧
    (∫ y, ‖electronLocalizationCoefficient L y x • v +
      electronLocalizationCoefficientDerivative L j y x • u‖ ^ 2 ∂volume) =
      ‖v‖ ^ 2 + (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u‖ ^ 2 := by
  have h₁ := (electronLocalizationCoefficient_sq_integrable L hL x).mul_const (‖v‖ ^ 2)
  have h₂ := (electronLocalizationCoefficient_cross_integrable L hL j x).mul_const (2 * (⟪v, u⟫_ℂ).re)
  have h₃ := (electronLocalizationCoefficientDerivative_sq_integrable L hL j x).mul_const (‖u‖ ^ 2)
  have he : (fun y => ‖electronLocalizationCoefficient L y x • v +
      electronLocalizationCoefficientDerivative L j y x • u‖ ^ 2) =
      fun y => (electronLocalizationCoefficient L y x ^ 2 * ‖v‖ ^ 2 +
        (electronLocalizationCoefficient L y x * electronLocalizationCoefficientDerivative L j y x) *
          (2 * (⟪v, u⟫_ℂ).re)) + electronLocalizationCoefficientDerivative L j y x ^ 2 * ‖u‖ ^ 2 := by
    funext y
    exact localization_fock_norm_expansion _ _ u v
  rw [he]
  refine ⟨(h₁.add h₂).add h₃, ?_⟩
  have hsplit := integral_add (h₁.add h₂) h₃
  have hsplit₂ := integral_add h₁ h₂
  simp only [Pi.add_apply, localizationDerivativeSquare] at hsplit hsplit₂
  rw [hsplit, hsplit₂, integral_mul_const, integral_mul_const, integral_mul_const,
    electronLocalizationCoefficient_integral_sq L hL x,
    electronLocalizationCoefficient_derivative_cancellation L hL j x,
    electronLocalizationCoefficientDerivative_integral_sq L hL j x]
  ring

end Spatial.Analysis
