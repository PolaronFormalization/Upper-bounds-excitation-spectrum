import ExcitationUpperBound.Energy.Cross.CrossFieldFreezing
import ExcitationUpperBound.Trial.EnergyFreezingScale
import ExcitationUpperBound.Trial.FrozenEnergyScale

/-! Matched-scale freezing bounds for the actual mixed field kernel. -/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory
namespace Spatial
open Analysis Bosons
variable {I J : Type*}

theorem scaledGaussianEnvelope_mono {k m : ℕ} (hkm : k≤m) {d e α : ℝ}
    (hde : d≤e) (hα : 0≤α) (y : Spatial.EuclideanSpace3) :
    scaledGaussianEnvelope k e α y≤scaledGaussianEnvelope m d α y := by
  exact mul_le_mul (pow_le_pow_right₀ (by nlinarith [mul_nonneg hα (norm_nonneg y)] : 1≤1+α*‖y‖) hkm)
    (gaussian_rate_mono hde) (Real.exp_pos _).le (by positivity)

theorem inverse_le_rpow_half {α t : ℝ} (hα : 1≤α) (ht : t≤2) :
    α⁻¹≤α^(-t/2) := by
  rw [← Real.rpow_neg_one α]
  exact Real.rpow_le_rpow_of_exponent_le hα (by linarith)

theorem inverse_sqrt_le_rpow_half {α t : ℝ} (hα : 1≤α) (ht : t≤1) :
    (Real.sqrt α)⁻¹≤α^(-t/2) := by
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  rw [Real.sqrt_eq_rpow,← Real.rpow_neg hα0.le]
  exact Real.rpow_le_rpow_of_exponent_le hα (by norm_num; linarith)

theorem crossCoefficient_matched_scale {α t : ℝ} (hα : 1≤α) (ht : t≤1)
    (y : Spatial.EuclideanSpace3) :
    1/Real.sqrt α+Real.sqrt α*(α⁻¹+‖y‖)≤2*α^(-t/2)*(1+α*‖y‖)^6 := by
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have hs : 0<Real.sqrt α := Real.sqrt_pos.mpr hα0
  have he : 1/Real.sqrt α+Real.sqrt α*(α⁻¹+‖y‖)=
      (Real.sqrt α)⁻¹*(2+α*‖y‖) := by
    field_simp
    nlinarith [Real.sq_sqrt hα0.le,mul_nonneg hα0.le (norm_nonneg y)]
  have hx : 0≤α*‖y‖ := mul_nonneg hα0.le (norm_nonneg y)
  have hp : 2+α*‖y‖≤2*(1+α*‖y‖)^6 := by
    have hpow : 1+α*‖y‖≤(1+α*‖y‖)^6 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1≤1+α*‖y‖) (show 1≤6 by omega)
    linarith
  rw [he]
  exact (mul_le_mul (inverse_sqrt_le_rpow_half hα ht) hp (by positivity)
    (Real.rpow_nonneg hα0.le _)).trans_eq (by ring)

theorem crossLocalWeyl_matched_scale {α t d : ℝ} (hα : 1≤α) (ht : t≤2)
    (hd : d≤pekarGaussianCoefficient/2) (y : Spatial.EuclideanSpace3) :
    pekarLocalWeylErrorPolynomial α y*Real.exp (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)≤
      pekarLocalWeylScaleConstant*α^(-t/2)*scaledGaussianEnvelope 6 d α y := by
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have h := mul_le_mul_of_nonneg_right (pekarLocalWeylErrorPolynomial_scale hα y)
    (Real.exp_pos (-(pekarGaussianCoefficient/2)*α^2*‖y‖^2)).le
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left (inverse_le_rpow_half hα ht)
    pekarLocalWeylScaleConstant_nonneg)
    (scaledGaussianEnvelope_mono (show 4≤6 by omega) hd hα0.le y)
    (scaledGaussianEnvelope_nonneg 4 (pekarGaussianCoefficient/2) hα0.le y)
    (by positivity [pekarLocalWeylScaleConstant_nonneg])
  apply h.trans
  convert hh using 1 <;> dsimp only [scaledGaussianEnvelope] <;> ring

theorem crossCoefficientGaussian_matched_scale {α t d : ℝ} (hα : 1≤α) (ht : t≤1)
    (hd : d≤pekarGaussianCoefficient) (y : Spatial.EuclideanSpace3) :
    (1/Real.sqrt α+Real.sqrt α*(α⁻¹+‖y‖))*Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)≤
      2*α^(-t/2)*scaledGaussianEnvelope 6 d α y := by
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have h := mul_le_mul (crossCoefficient_matched_scale hα ht y)
    (gaussian_rate_mono (α := α) (r := ‖y‖) hd) (Real.exp_pos _).le (by positivity)
  exact h.trans_eq (by dsimp only [scaledGaussianEnvelope]; ring)

theorem crossTranslationExponent_le_halfExponent (r : ℕ) :
    1-(1:ℝ)/(r:ℝ)≤1-(1/2:ℝ)/(r:ℝ) := by
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num : (1/2:ℝ)≤1)
    (Nat.cast_nonneg r)) 1

/-- The exact phase and Fock-translation error, at the physical choice
R=L=α, has every exponent needed for the final variational estimate. -/
theorem pekarSelectedCrossField_matched_freezing [Countable I]
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n r : ℕ) (hr : 0<r)
    (A : Spatial.Bosons.OneBoson →L[ℂ] Spatial.Bosons.OneBoson) {q : ℝ} (hq : 0≤q) (hq1 : q<1) :
    ∃ d : ℝ,0<d ∧ ∃ C : ℝ,0≤C ∧
      ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (α : ℝ) (hα : 1≤α)
      (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η) (v : Fin (n+1) → ℂ)
      (M : ℝ) (hM : 0<M),1≤M → ∀ P y : Spatial.EuclideanSpace3,
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α → ‖y‖≤pekarTranslationVacuumRadius →
      ‖pekarCrossFieldKernel b bF A α P α (lt_of_lt_of_le zero_lt_one hα)
          α (lt_of_lt_of_le zero_lt_one hα) M hM (a.numberTrialMap v) y-
        pekarFrozenCrossFieldKernel bF A α P α (lt_of_lt_of_le zero_lt_one hα)
          α (lt_of_lt_of_le zero_lt_one hα) M hM (a.numberTrialMap v) y‖≤
        C*α^(-((1-(1:ℝ)/(r:ℝ))*q)/2)*scaledGaussianEnvelope 6 d α y*‖a.physicalVector v‖^2 := by
  obtain ⟨c,hc,C,hC,h⟩ := pekarSelectedCrossField_freezing (I := I) b n r hr A hq hq1.le
  let D := pekarCrossGaussianConstant n A
  have hD : 0≤D := pekarCrossGaussianConstant_nonneg n A
  refine ⟨c*(1-q),mul_pos hc (sub_pos.mpr hq1),pekarWeylFreezingCoefficient C D q,
    pekarWeylFreezingCoefficient_nonneg hC hD q,?_⟩
  intro bF α hα ε η a v M hM hM1 P y hP hy
  have hα0 : 0<α := lt_of_lt_of_le zero_lt_one hα
  have hscale := pekarWeylFreezingBound_matched_scale hc.le hC hD
    (trialTranslationExponent_nonneg r hr).2 (sub_le_self 1 (by positivity)) hq hq1.le
    (mul_le_mul_of_nonneg_right (crossTranslationExponent_le_halfExponent r) hq) hα P y hP
    (hy.trans pekarTranslationVacuumRadius_le_one)
  have hscaled : pekarWeylFreezingBound c C D (1-(1/2:ℝ)/(r:ℝ)) q α α P y≤
      pekarWeylFreezingCoefficient C D q*α^(-((1-(1:ℝ)/(r:ℝ))*q)/2)*
        scaledGaussianEnvelope 6 (c*(1-q)) α y := by
    apply hscale.trans
    have hg := mul_le_mul_of_nonneg_left
      (scaledGaussianEnvelope_mono (d := c*(1-q)) (show 3≤6 by omega) le_rfl hα0.le y)
      (show 0≤pekarWeylFreezingCoefficient C D q*α^(-((1-(1:ℝ)/(r:ℝ))*q)/2) by
        positivity [pekarWeylFreezingCoefficient_nonneg hC hD q])
    convert hg using 1 <;> dsimp only [scaledGaussianEnvelope] <;> ring
  exact (h bF α hα0 hα ε η a v α hα0 hα M hM hM1 α hα0 P y).trans
    (mul_le_mul_of_nonneg_right hscaled (sq_nonneg _))

end Spatial
