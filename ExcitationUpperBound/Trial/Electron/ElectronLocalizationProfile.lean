import ExcitationUpperBound.Analysis.CompactTestProfiles
import StrongCoupling.Spatial.Analysis.L2Quotient

/-! The literal normalized compact profile for electron localization, obtained
from the fixed mollifier without changing any existing profile. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff
namespace Spatial.Analysis

def electronLocalizationProfileNorm : ℝ := ‖CompactSchwartzTest.toLp 2 compactRadialMollifier‖

lemma electronLocalizationProfileNorm_pos : 0 < electronLocalizationProfileNorm := by
  have hn0 : 0 ≤ electronLocalizationProfileNorm := norm_nonneg _
  by_contra hp
  have hn : electronLocalizationProfileNorm = 0 := le_antisymm (le_of_not_gt hp) hn0
  have hz : CompactSchwartzTest.toLp 2 compactRadialMollifier = 0 := norm_eq_zero.mp hn
  have ha : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, unitRadialMollifier x = 0 := by
    filter_upwards [CompactSchwartzTest.toLp_ae 2 compactRadialMollifier,
      Lp.coeFn_zero ℂ 2 (volume : Measure Spatial.EuclideanSpace3)] with x hx hzero
    rw [hz] at hx
    have hc : (unitRadialMollifier x : ℂ) = 0 := hx.symm.trans hzero
    exact_mod_cast hc
  have hi : (∫ x, unitRadialMollifier x ∂volume) = 0 := integral_eq_zero_of_ae ha
  rw [unitRadialMollifier_integral] at hi
  exact one_ne_zero hi

/-- Real C∞ profile supported in the unit ball, normalized in actual spatial L². -/
def electronLocalizationProfile (x : Spatial.EuclideanSpace3) : ℝ :=
  electronLocalizationProfileNorm⁻¹ * unitRadialMollifier x

def electronLocalizationTest : CompactSchwartzTest :=
  CompactSchwartzTest.smul (electronLocalizationProfileNorm⁻¹ : ℂ) compactRadialMollifier

lemma electronLocalizationTest_apply (x : Spatial.EuclideanSpace3) :
    electronLocalizationTest.val x = (electronLocalizationProfile x : ℂ) := by
  simp only [electronLocalizationTest, CompactSchwartzTest.smul_apply,
    compactRadialMollifier_apply, electronLocalizationProfile, Complex.ofReal_mul,
    Complex.ofReal_inv, smul_eq_mul]

lemma electronLocalizationProfile_contDiff : ContDiff ℝ ∞ electronLocalizationProfile :=
  contDiff_const.mul unitRadialMollifier_contDiff

lemma electronLocalizationProfile_nonneg (x : Spatial.EuclideanSpace3) :
    0 ≤ electronLocalizationProfile x :=
  mul_nonneg (inv_nonneg.mpr electronLocalizationProfileNorm_pos.le) (unitRadialMollifier_nonneg x)

lemma electronLocalizationProfile_support : tsupport electronLocalizationProfile ⊆
    Metric.closedBall (0 : Spatial.EuclideanSpace3) 1 :=
  (tsupport_mul_subset_right : tsupport electronLocalizationProfile ⊆ tsupport unitRadialMollifier).trans
    unitRadialMollifier_support

lemma electronLocalizationProfile_hasCompactSupport : HasCompactSupport electronLocalizationProfile :=
  (isCompact_closedBall (0 : Spatial.EuclideanSpace3) 1).of_isClosed_subset
    (isClosed_tsupport _) electronLocalizationProfile_support

lemma electronLocalizationTest_L2_norm : ‖CompactSchwartzTest.toLp 2 electronLocalizationTest‖ = 1 := by
  change ‖(SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Spatial.EuclideanSpace3))
    ((electronLocalizationProfileNorm⁻¹ : ℂ) • compactRadialMollifier.val)‖ = 1
  rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg electronLocalizationProfileNorm_pos.le]
  change electronLocalizationProfileNorm⁻¹ * electronLocalizationProfileNorm = 1
  exact inv_mul_cancel₀ electronLocalizationProfileNorm_pos.ne'

/-- The source normalization ∫χ²=1, with the fixed physical spatial volume. -/
theorem electronLocalizationProfile_integral_sq :
    (∫ x : Spatial.EuclideanSpace3, electronLocalizationProfile x ^ 2 ∂volume) = 1 := by
  have he := l2_norm_sq (𝕜 := ℂ) (CompactSchwartzTest.toLp 2 electronLocalizationTest)
  have ha : (∫ x : Spatial.EuclideanSpace3,
      ‖CompactSchwartzTest.toLp 2 electronLocalizationTest x‖ ^ 2 ∂volume) =
      ∫ x : Spatial.EuclideanSpace3, electronLocalizationProfile x ^ 2 ∂volume := by
    apply integral_congr_ae
    filter_upwards [CompactSchwartzTest.toLp_ae 2 electronLocalizationTest] with x hx
    rw [hx, electronLocalizationTest_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [electronLocalizationTest_L2_norm, one_pow, ha] at he
  exact he.symm

end Spatial.Analysis
