import ExcitationUpperBound.Trial.Electron.ElectronLocalizationProfile
import ExcitationUpperBound.Analysis.Translation.SpatialAffineMeasure

/-! The source L^(-3/2)χ((x-y)/L) and its exact center mass normalization. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

/-- Real localization multiplier, with y the center and x the electron position. -/
def electronLocalizationCoefficient (L : ℝ) (y x : Spatial.EuclideanSpace3) : ℝ :=
  dilationAmplitude L * electronLocalizationProfile (L⁻¹ • (x - y))

lemma electronLocalizationCoefficient_continuous (L : ℝ) :
    Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      electronLocalizationCoefficient L p.1 p.2) := by
  unfold electronLocalizationCoefficient
  have harg : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      L⁻¹ • (p.2 - p.1)) := by fun_prop
  exact continuous_const.mul (electronLocalizationProfile_contDiff.continuous.comp harg)

lemma electronLocalizationCoefficient_integral_sq (L : ℝ) (hL : 0 < L)
    (x : Spatial.EuclideanSpace3) :
    (∫ y, electronLocalizationCoefficient L y x ^ 2 ∂volume) = 1 := by
  let F : Spatial.EuclideanSpace3 → ℝ := fun z =>
    (dilationAmplitude L * electronLocalizationProfile (L⁻¹ • z)) ^ 2
  have ht := ((volume : Measure Spatial.EuclideanSpace3).measurePreserving_sub_left x).integral_comp
    (Homeomorph.subLeft x).measurableEmbedding F
  change (∫ y, F (x - y) ∂volume) = 1
  rw [ht]
  change (∫ z, (dilationAmplitude L * electronLocalizationProfile (L⁻¹ • z)) ^ 2 ∂volume) = 1
  simp_rw [mul_pow]
  rw [integral_const_mul, scale_integral L⁻¹ (inv_ne_zero hL.ne')
    (fun z => electronLocalizationProfile z ^ 2)
    ((electronLocalizationProfile_contDiff.continuous.pow 2).stronglyMeasurable),
    electronLocalizationProfile_integral_sq, mul_one,
    ← inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hL.le 3)]
  exact dilationAmplitude_sq L hL

/-- The literal electron localization vanishes outside the radius-L ball. -/
lemma electronLocalizationCoefficient_eq_zero_of_norm_gt (L : ℝ) (hL : 0 < L)
    (x y : Spatial.EuclideanSpace3) (hxy : L < ‖x - y‖) :
    electronLocalizationCoefficient L y x = 0 := by
  have hz : electronLocalizationProfile (L⁻¹ • (x - y)) = 0 := by
    by_contra hn
    have hm := electronLocalizationProfile_support (subset_tsupport _ hn)
    have hnorm : ‖L⁻¹ • (x - y)‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)] at hnorm
    have he : ‖x - y‖ ≤ L := by
      have hd : ‖x - y‖ / L ≤ 1 := by simpa only [div_eq_mul_inv, mul_comm] using hnorm
      have hh := (div_le_iff₀ hL).mp hd
      simpa only [one_mul] using hh
    exact (not_le_of_gt hxy) he
  simp only [electronLocalizationCoefficient, hz, mul_zero]

/-- A genuine global bound for the fixed profile, sufficient for actual L² multipliers. -/
lemma exists_electronLocalizationProfile_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Spatial.EuclideanSpace3, |electronLocalizationProfile x| ≤ C := by
  obtain ⟨B, hB⟩ := electronLocalizationProfile_hasCompactSupport.exists_bound_of_continuous
    electronLocalizationProfile_contDiff.continuous
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro x
  calc
    _ ≤ B := by simpa only [Real.norm_eq_abs] using hB x
    _ ≤ _ := le_max_left _ _

end Spatial.Analysis
