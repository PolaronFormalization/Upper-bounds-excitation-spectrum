import ExcitationUpperBound.Trial.Electron.ElectronLocalizationScaling
import StrongCoupling.Spatial.Fock.Sectors
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact localization mass resolution on the original electron-phonon L²
space. No kinetic IMS identity or singular-form transport is assumed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Spatial.Analysis

private def localizationProfileBound : ℝ := Classical.choose exists_electronLocalizationProfile_bound
private lemma localizationProfileBound_nonneg : 0 ≤ localizationProfileBound :=
  (Classical.choose_spec exists_electronLocalizationProfile_bound).1
private lemma localizationProfileBound_le (x : Spatial.EuclideanSpace3) :
    |electronLocalizationProfile x| ≤ localizationProfileBound :=
  (Classical.choose_spec exists_electronLocalizationProfile_bound).2 x

private lemma localizationCoefficient_bound (L : ℝ) (y x : Spatial.EuclideanSpace3) :
    ‖(electronLocalizationCoefficient L y x : ℂ)‖ ≤ |dilationAmplitude L| * localizationProfileBound := by
  rw [Complex.norm_real, Real.norm_eq_abs, electronLocalizationCoefficient, abs_mul]
  exact mul_le_mul_of_nonneg_left (localizationProfileBound_le _) (abs_nonneg _)

/-- The actual source localized vector Ψ_y(x)=L^(-3/2)χ((x-y)/L)Ψ(x). -/
def electronLocalization (L : ℝ) (y : Spatial.EuclideanSpace3) :
    Spatial.Bosons.ElectronPhononSpace →L[ℂ] Spatial.Bosons.ElectronPhononSpace :=
  boundedMultiplier (fun x => (electronLocalizationCoefficient L y x : ℂ))
    (Complex.continuous_ofReal.comp ((electronLocalizationCoefficient_continuous L).comp
      (continuous_const.prodMk continuous_id))).measurable
    (C := |dilationAmplitude L| * localizationProfileBound)
    (Eventually.of_forall (localizationCoefficient_bound L y))

lemma electronLocalization_ae (L : ℝ) (y : Spatial.EuclideanSpace3)
    (Ψ : Spatial.Bosons.ElectronPhononSpace) :
    electronLocalization L y Ψ =ᵐ[(volume : Measure Spatial.EuclideanSpace3)]
      fun x => (electronLocalizationCoefficient L y x : ℂ) • Ψ x :=
  (boundedMultiplier_ae _ _ _ Ψ).symm

lemma electronLocalization_norm_sq (L : ℝ) (y : Spatial.EuclideanSpace3)
    (Ψ : Spatial.Bosons.ElectronPhononSpace) :
    ‖electronLocalization L y Ψ‖ ^ 2 =
      ∫ x, electronLocalizationCoefficient L y x ^ 2 * ‖Ψ x‖ ^ 2 ∂volume := by
  rw [l2_norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [electronLocalization_ae L y Ψ] with x hx
  rw [hx, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma localizationCoefficient_sq_integrable (L : ℝ) (hL : 0 < L)
    (x : Spatial.EuclideanSpace3) :
    Integrable (fun y => electronLocalizationCoefficient L y x ^ 2)
      (volume : Measure Spatial.EuclideanSpace3) := by
  have hc : Continuous (fun y => electronLocalizationCoefficient L y x ^ 2) :=
    (((electronLocalizationCoefficient_continuous L).comp
      (continuous_id.prodMk continuous_const)).pow 2)
  have hs : tsupport (fun y => electronLocalizationCoefficient L y x ^ 2) ⊆ Metric.closedBall x L := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    by_contra hn
    have hd : L < ‖x - y‖ := by
      have hh : ¬ dist y x ≤ L := by simpa only [Metric.mem_closedBall] using hn
      have hh' : L < dist y x := lt_of_not_ge hh
      simpa only [dist_eq_norm, norm_sub_rev] using hh'
    have he := electronLocalizationCoefficient_eq_zero_of_norm_gt L hL x y hd
    exact hy (by
      change electronLocalizationCoefficient L y x ^ 2 = 0
      rw [he]
      norm_num)
  exact hc.integrable_of_hasCompactSupport
    ((isCompact_closedBall x L).of_isClosed_subset (isClosed_tsupport _) hs)

/-- The real nonnegative joint mass integrand is genuinely integrable. -/
lemma electronLocalization_mass_integrable (L : ℝ) (hL : 0 < L)
    (Ψ : Spatial.Bosons.ElectronPhononSpace) :
    Integrable (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      electronLocalizationCoefficient L p.1 p.2 ^ 2 * ‖Ψ p.2‖ ^ 2)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  let J : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → ℝ := fun p =>
    electronLocalizationCoefficient L p.1 p.2 ^ 2 * ‖Ψ p.2‖ ^ 2
  have hm : Measurable J :=
    ((electronLocalizationCoefficient_continuous L).measurable.pow_const 2).mul
      (((Lp.stronglyMeasurable Ψ).norm.measurable.comp measurable_snd).pow_const 2)
  have hn (p) : 0 ≤ J p := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hi (x : Spatial.EuclideanSpace3) :
      (∫⁻ y, ENNReal.ofReal (J (y, x)) ∂volume) = ENNReal.ofReal (‖Ψ x‖ ^ 2) := by
    have hcoef : Measurable (fun y => ENNReal.ofReal (electronLocalizationCoefficient L y x ^ 2)) :=
      (((electronLocalizationCoefficient_continuous L).comp
        (continuous_id.prodMk continuous_const)).measurable.pow_const 2).ennreal_ofReal
    change (∫⁻ y, ENNReal.ofReal (electronLocalizationCoefficient L y x ^ 2 * ‖Ψ x‖ ^ 2) ∂volume) = _
    simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_mul_const _ hcoef,
      ← ofReal_integral_eq_lintegral_ofReal (localizationCoefficient_sq_integrable L hL x)
        (Eventually.of_forall (fun _ => sq_nonneg _)),
      electronLocalizationCoefficient_integral_sq L hL x, ENNReal.ofReal_one, one_mul]
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)).mpr ?_⟩
  rw [lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
  simp_rw [hi]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x => sq_nonneg ‖Ψ x‖))).mp
    ((Lp.memLp Ψ).integrable_norm_pow (p := 2) (by norm_num)).hasFiniteIntegral

/-- Exact original-space source mass resolution, as an ordinary finite integral. -/
theorem electronLocalization_mass_resolution (L : ℝ) (hL : 0 < L)
    (Ψ : Spatial.Bosons.ElectronPhononSpace) :
    Integrable (fun y : Spatial.EuclideanSpace3 => ‖electronLocalization L y Ψ‖ ^ 2) volume ∧
      (∫ y : Spatial.EuclideanSpace3, ‖electronLocalization L y Ψ‖ ^ 2 ∂volume) = ‖Ψ‖ ^ 2 := by
  have hJ := electronLocalization_mass_integrable L hL Ψ
  constructor
  · have hi := hJ.integral_prod_left
    simpa only [← electronLocalization_norm_sq] using hi
  · simp_rw [electronLocalization_norm_sq]
    rw [integral_integral_swap hJ]
    calc
      _ = ∫ x, (∫ y, electronLocalizationCoefficient L y x ^ 2 ∂volume) * ‖Ψ x‖ ^ 2 ∂volume := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => integral_mul_const _ _)
      _ = ∫ x, ‖Ψ x‖ ^ 2 ∂volume := by simp_rw [electronLocalizationCoefficient_integral_sq L hL, one_mul]
      _ = _ := (l2_norm_sq (𝕜 := ℂ) Ψ).symm

end Spatial.Analysis
