import ExcitationUpperBound.Analysis.LpTranslationOrbit
import ExcitationUpperBound.Analysis.ScaledCompactTests
import ExcitationUpperBound.Analysis.Translation.TranslationConvolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Spatial.Analysis

/-- The actual fixed radial mollifier at positive scale, as an `L¹` class. -/
def mollifierLp (ε : ℝ) (hε : 0 < ε) :
    Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3) :=
  CompactSchwartzTest.toLp 1 (compactScaledMollifier ε hε)

lemma mollifierLp_ae (ε : ℝ) (hε : 0 < ε) :
    mollifierLp ε hε =ᵐ[volume] fun x => (spatialMollifier ε x : ℂ) :=
  CompactSchwartzTest.toLp_ae 1 (compactScaledMollifier ε hε)

lemma spatialMollifier_integrable (ε : ℝ) (hε : 0 < ε) :
    Integrable (spatialMollifier ε) volume :=
  (spatialMollifier_contDiff ε).continuous.integrable_of_hasCompactSupport
    (spatialMollifier_hasCompactSupport hε)

lemma mollifierLp_integral (ε : ℝ) (hε : 0 < ε) :
    (∫ x, mollifierLp ε hε x ∂volume) = 1 := by
  calc
    (∫ x, mollifierLp ε hε x ∂volume) = ∫ x, (spatialMollifier ε x : ℂ) ∂volume :=
      integral_congr_ae (mollifierLp_ae ε hε)
    _ = 1 := compactScaledMollifier_integral ε hε

lemma mollifierLp_norm (ε : ℝ) (hε : 0 < ε) : ‖mollifierLp ε hε‖ = 1 := by
  rw [L1.norm_eq_integral_norm]
  calc
    (∫ x, ‖mollifierLp ε hε x‖ ∂volume) = ∫ x, spatialMollifier ε x ∂volume := by
      apply integral_congr_ae
      filter_upwards [mollifierLp_ae ε hε] with x hx
      rw [hx, Complex.norm_real, Real.norm_of_nonneg (spatialMollifier_nonneg hε x)]
    _ = 1 := spatialMollifier_integral hε

/-- Mollification is an integral of represented translation vectors. -/
def mollifiedLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (ε : ℝ) (hε : 0 < ε)
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) :
    Lp ℂ p (volume : Measure Spatial.EuclideanSpace3) :=
  translationConvolution p (mollifierLp ε hε) u

lemma mollifiedLp_norm_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (ε : ℝ) (hε : 0 < ε)
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) :
    ‖mollifiedLp p ε hε u‖ ≤ ‖u‖ := by
  simpa only [mollifiedLp, mollifierLp_norm, one_mul] using
    norm_translationConvolution_le p (mollifierLp ε hε) u

lemma mollifiedLp_sub_eq_integral (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (ε : ℝ) (hε : 0 < ε)
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) :
    mollifiedLp p ε hε u - u =
      ∫ a, mollifierLp ε hε a • (lpTranslation p a u - u) := by
  have hi := integrable_translationConvolution p hp (mollifierLp ε hε) u
  have hc := (L1.integrable_coeFn (mollifierLp ε hε)).smul_const u
  have hmass : (∫ a, mollifierLp ε hε a • u) = u := by
    rw [integral_smul_const, mollifierLp_integral, one_smul]
  calc
    mollifiedLp p ε hε u - u =
        (∫ a, mollifierLp ε hε a • lpTranslation p a u) -
          (∫ a, mollifierLp ε hε a • u) := by rw [hmass]; rfl
    _ = ∫ a, (mollifierLp ε hε a • lpTranslation p a u - mollifierLp ε hε a • u) :=
      (integral_sub hi hc).symm
    _ = _ := by simp only [smul_sub]

/-- Positivity, unit mass, and the actual shrinking support turn a local translation
estimate into a quantitative mollification estimate. -/
lemma mollifiedLp_sub_norm_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (ε : ℝ) (hε : 0 < ε)
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) (δ : ℝ)
    (hb : ∀ a : Spatial.EuclideanSpace3, ‖a‖ ≤ ε → ‖lpTranslation p a u - u‖ ≤ δ) :
    ‖mollifiedLp p ε hε u - u‖ ≤ δ := by
  rw [mollifiedLp_sub_eq_integral p hp ε hε u]
  calc
    ‖∫ a, mollifierLp ε hε a • (lpTranslation p a u - u)‖ ≤
        ∫ a, spatialMollifier ε a * δ := by
      apply norm_integral_le_of_norm_le ((spatialMollifier_integrable ε hε).mul_const δ)
      filter_upwards [mollifierLp_ae ε hε] with a ha
      rw [norm_smul, ha, Complex.norm_real,
        Real.norm_of_nonneg (spatialMollifier_nonneg hε a)]
      by_cases hz : spatialMollifier ε a = 0
      · simp only [hz, zero_mul, le_refl]
      · have hs := spatialMollifier_support hε (subset_tsupport _ hz)
        have hn : ‖a‖ ≤ ε := by simpa only [Metric.mem_closedBall, dist_zero_right] using hs
        exact mul_le_mul_of_nonneg_left (hb a hn) (spatialMollifier_nonneg hε a)
    _ = δ := by rw [integral_mul_const, spatialMollifier_integral hε, one_mul]

/-- Approximation by the fixed radial mollifier at all sufficiently small positive scales. -/
lemma mollifiedLp_approximates (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) :
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ ε : ℝ, ∀ hε : 0 < ε, ε ≤ η → ‖mollifiedLp p ε hε u - u‖ ≤ δ := by
  intro δ hδ
  obtain ⟨η, hη, hb⟩ := lpTranslation_local_norm_sub_bound p hp u δ hδ
  refine ⟨η, hη, ?_⟩
  intro ε hε hεη
  exact mollifiedLp_sub_norm_le p hp ε hε u δ (fun a ha => hb a (ha.trans hεη))

end Spatial.Analysis
