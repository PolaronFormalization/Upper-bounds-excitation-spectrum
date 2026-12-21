import ExcitationUpperBound.Analysis.TestFunctionScaling
import ExcitationUpperBound.Analysis.FiniteLpRestriction
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Spatial.Analysis

def cutoffRepresentative (R : ℝ) (u : Spatial.EuclideanSpace3 → ℂ)
    (x : Spatial.EuclideanSpace3) : ℂ := (spatialCutoff R x : ℂ) * u x

lemma cutoffRepresentative_norm_le (R : ℝ) (u : Spatial.EuclideanSpace3 → ℂ)
    (x : Spatial.EuclideanSpace3) : ‖cutoffRepresentative R u x‖ ≤ ‖u x‖ := by
  rw [cutoffRepresentative, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (spatialCutoff_nonneg R x)]
  exact (mul_le_mul_of_nonneg_right (spatialCutoff_le_one R x) (norm_nonneg _)).trans_eq
    (one_mul _)

lemma cutoffRepresentative_sub_norm_le (R : ℝ) (u : Spatial.EuclideanSpace3 → ℂ)
    (x : Spatial.EuclideanSpace3) : ‖cutoffRepresentative R u x - u x‖ ≤ ‖u x‖ := by
  have he : cutoffRepresentative R u x - u x = ((spatialCutoff R x - 1 : ℝ) : ℂ) * u x := by
    simp only [cutoffRepresentative, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (spatialCutoff_le_one R x))]
  exact (mul_le_mul_of_nonneg_right (by linarith [spatialCutoff_nonneg R x])
    (norm_nonneg _)).trans_eq (one_mul _)

lemma cutoffRepresentative_memLp (p : ℝ≥0∞) (R : ℝ)
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) :
    MemLp (cutoffRepresentative R u) p volume := by
  have hm : AEStronglyMeasurable (cutoffRepresentative R (u : Spatial.EuclideanSpace3 → ℂ))
      (volume : Measure Spatial.EuclideanSpace3) :=
    (((Complex.continuous_ofReal.comp (spatialCutoff_contDiff R).continuous).stronglyMeasurable.mul
      (Lp.stronglyMeasurable u)).aestronglyMeasurable)
  have hb : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖cutoffRepresentative R (u : Spatial.EuclideanSpace3 → ℂ) x‖ ≤ 1 * ‖u x‖ :=
    Eventually.of_forall (fun x => by
      simpa only [one_mul] using
        (cutoffRepresentative_norm_le R (u : Spatial.EuclideanSpace3 → ℂ) x))
  exact (Lp.memLp u).of_le_mul hm hb

def cutoffLp (p : ℝ≥0∞) (R : ℝ)
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3) :=
  (cutoffRepresentative_memLp p R u).toLp (cutoffRepresentative R u)

lemma cutoffLp_ae (p : ℝ≥0∞) (R : ℝ)
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) :
    cutoffLp p R u =ᵐ[volume] cutoffRepresentative R u :=
  (cutoffRepresentative_memLp p R u).coeFn_toLp

lemma norm_cutoffLp_le (p : ℝ≥0∞) (R : ℝ)
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) : ‖cutoffLp p R u‖ ≤ ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top
  apply eLpNorm_mono_ae (Lp.memLp (cutoffLp p R u)).aestronglyMeasurable
  filter_upwards [cutoffLp_ae p R u] with x hx
  rw [hx]
  exact cutoffRepresentative_norm_le R u x

lemma cutoffRepresentative_support {R : ℝ} (hR : 0 < R)
    (u : Spatial.EuclideanSpace3 → ℂ) :
    tsupport (cutoffRepresentative R u) ⊆ Metric.closedBall 0 (2 * R) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hx (by simp [cutoffRepresentative, spatialCutoff_eq_zero hR (le_of_lt (lt_of_not_ge h))])

lemma cutoffRepresentative_hasCompactSupport {R : ℝ} (hR : 0 < R)
    (u : Spatial.EuclideanSpace3 → ℂ) : HasCompactSupport (cutoffRepresentative R u) :=
  (isCompact_closedBall (0 : Spatial.EuclideanSpace3) (2 * R)).of_isClosed_subset
    (isClosed_tsupport _) (cutoffRepresentative_support hR u)

lemma cutoffRepresentative_integrable (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {R : ℝ} (hR : 0 < R)
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (cutoffRepresentative R u) volume := by
  let s := Metric.closedBall (0 : Spatial.EuclideanSpace3) (2 * R)
  letI : IsFiniteMeasure ((volume : Measure Spatial.EuclideanSpace3).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hi : IntegrableOn (cutoffRepresentative R u) s volume :=
    (Lp.integrableOn_of_finiteRestriction volume p hp s (cutoffLp p R u)).congr
      (ae_restrict_of_ae (cutoffLp_ae p R u))
  have he : s.indicator (cutoffRepresentative R u) = cutoffRepresentative R u := by
    funext x
    by_cases hx : x ∈ s
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      apply Eq.symm
      by_contra hz
      exact hx (cutoffRepresentative_support hR u (subset_tsupport _ hz))
  rw [← he]
  exact hi.integrable_indicator measurableSet_closedBall

lemma cutoffRepresentative_eventually_eq (u : Spatial.EuclideanSpace3 → ℂ)
    (x : Spatial.EuclideanSpace3) :
    ∀ᶠ n : ℕ in atTop, cutoffRepresentative ((n : ℝ) + 1) u x = u x := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  have hx : ‖x‖ ≤ (n : ℝ) + 1 := by
    have hh : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  simp only [cutoffRepresentative, spatialCutoff_eq_one hpos hx, Complex.ofReal_one, one_mul]

lemma tendsto_eLpNorm_cutoffRepresentative_sub (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) :
    Tendsto (fun n : ℕ => eLpNorm (cutoffRepresentative ((n : ℝ) + 1) u - (u : Spatial.EuclideanSpace3 → ℂ)) p volume)
      atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hm (n : ℕ) := ((cutoffRepresentative_memLp p ((n : ℝ) + 1) u).sub (Lp.memLp u)).aestronglyMeasurable
  have hD : Tendsto (fun n : ℕ => ∫⁻ x,
      ‖cutoffRepresentative ((n : ℝ) + 1) u x - u x‖ₑ ^ p.toReal ∂volume) atTop (𝓝 0) := by
    suffices Tendsto (fun n : ℕ => ∫⁻ x,
        ‖cutoffRepresentative ((n : ℝ) + 1) u x - u x‖ₑ ^ p.toReal ∂volume)
        atTop (𝓝 (∫⁻ _x : Spatial.EuclideanSpace3, (0 : ℝ≥0∞) ∂volume)) by
      simpa only [lintegral_zero] using this
    apply tendsto_lintegral_of_dominated_convergence (fun x => ‖u x‖ₑ ^ p.toReal)
    · intro n
      exact (((Complex.continuous_ofReal.comp (spatialCutoff_contDiff ((n : ℝ) + 1)).continuous).stronglyMeasurable.mul
        (Lp.stronglyMeasurable u)).sub (Lp.stronglyMeasurable u)).measurable.eNorm.pow_const p.toReal
    · intro n
      exact Eventually.of_forall (fun x => ENNReal.rpow_le_rpow
        ((eNorm_le_iff_norm_le).mpr (cutoffRepresentative_sub_norm_le _ u x)) hpr.le)
    · exact (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp (Lp.memLp u)).ne
    · exact Eventually.of_forall (fun x => by
        apply tendsto_const_nhds.congr'
        filter_upwards [cutoffRepresentative_eventually_eq u x] with n hn
        simp only [hn, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hpr])
  have hpow := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto.comp hD
  simpa only [Function.comp_def, Pi.sub_apply, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hm _),
    ENNReal.zero_rpow_of_pos (div_pos zero_lt_one hpr)] using hpow

theorem cutoffLp_tendsto (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) :
    Tendsto (fun n : ℕ => cutoffLp p ((n : ℝ) + 1) u) atTop (𝓝 u) := by
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n : ℕ => cutoffRepresentative ((n : ℝ) + 1) u)
    (fun n => cutoffRepresentative_memLp p ((n : ℝ) + 1) u) u (Lp.memLp u)).mpr
      (tendsto_eLpNorm_cutoffRepresentative_sub p hp u)
  simpa only [cutoffLp, Lp.toLp_coeFn] using h

theorem norm_cutoffLp_sub_tendsto (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) :
    Tendsto (fun n : ℕ => ‖cutoffLp p ((n : ℝ) + 1) u - u‖) atTop (𝓝 0) := by
  simpa only [sub_self, norm_zero] using ((cutoffLp_tendsto p hp u).sub
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => u) atTop (𝓝 u))).norm

end Spatial.Analysis
