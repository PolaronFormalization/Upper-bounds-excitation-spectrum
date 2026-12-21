import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The scalar half-power heat multiplier: exact Gamma normalization, finite
positive-time cutoff bounds, and the source's explicit exhausting cutoffs. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Spatial.Analysis

/-- The scalar heat multiplier integrand in the physical frequency radius. -/
def rieszHeatScalarIntegrand (q t : ℝ) : ℝ :=
  t ^ (-(1 : ℝ) / 2) * Real.exp (-t * q ^ 2)

lemma rieszHeatScalarIntegrand_nonneg (q : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ rieszHeatScalarIntegrand q t :=
  mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le

lemma integrableOn_rieszHeatScalarIntegrand {q : ℝ} (hq : 0 < q) :
    IntegrableOn (rieszHeatScalarIntegrand q) (Ioi 0) volume := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := -(1 : ℝ) / 2) (b := q ^ 2)
    (by norm_num) (by norm_num) (sq_pos_of_pos hq)
  apply hi.congr
  exact Eventually.of_forall (fun t => by
    change t ^ (-(1 : ℝ) / 2) * Real.exp (-(q ^ 2) * t ^ (1 : ℝ)) =
      rieszHeatScalarIntegrand q t
    unfold rieszHeatScalarIntegrand
    simp only [Real.rpow_one]
    congr 1
    congr 1
    ring)

/-- The exact scalar Gamma integral has normalization q⁻¹ for positive q. -/
theorem integral_rieszHeatScalarIntegrand {q : ℝ} (hq : 0 < q) :
    (1 / Real.sqrt Real.pi) * (∫ t in Ioi (0 : ℝ), rieszHeatScalarIntegrand q t) = q⁻¹ := by
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (1 / 2 : ℝ)) (r := q ^ 2) (by norm_num) (sq_pos_of_pos hq)
  have hi : (∫ t in Ioi (0 : ℝ), rieszHeatScalarIntegrand q t) =
      (1 / q ^ 2) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    simpa only [show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by norm_num,
      rieszHeatScalarIntegrand, neg_mul, mul_comm] using he
  rw [hi, Real.Gamma_one_half_eq]
  have hp : (1 / q ^ 2) ^ (1 / 2 : ℝ) = q⁻¹ := by
    rw [one_div, Real.inv_rpow (sq_nonneg q), ← Real.sqrt_eq_rpow, Real.sqrt_sq hq.le]
  rw [hp]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- The actual scalar cutoff used by the finite heat kernels. -/
def rieszHeatCutoffMultiplier (ε R q : ℝ) : ℝ :=
  (1 / Real.sqrt Real.pi) * ∫ t in Icc ε R, rieszHeatScalarIntegrand q t

lemma rieszHeatCutoffMultiplier_nonneg {ε R : ℝ} (hε : 0 < ε) (q : ℝ) :
    0 ≤ rieszHeatCutoffMultiplier ε R q := by
  apply mul_nonneg (by positivity)
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact rieszHeatScalarIntegrand_nonneg q (hε.trans_le ht.1)

/-- Every finite positive-time cutoff is dominated by the full inverse-radius multiplier. -/
theorem rieszHeatCutoffMultiplier_le {ε R q : ℝ} (hε : 0 < ε) (_hεR : ε ≤ R) (hq : 0 < q) :
    rieszHeatCutoffMultiplier ε R q ≤ q⁻¹ := by
  rw [← integral_rieszHeatScalarIntegrand hq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply setIntegral_mono_set (integrableOn_rieszHeatScalarIntegrand hq)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact rieszHeatScalarIntegrand_nonneg q ht
  · exact Eventually.of_forall (fun t ht => hε.trans_le ht.1)

private def rieszHeatCutoffSet (n : ℕ) : Set ℝ := Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)

private lemma monotone_rieszHeatCutoffSet : Monotone rieszHeatCutoffSet := by
  intro n m hnm t ht
  have hnmR : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
  have hinv : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
    simpa only [one_div] using inv_anti₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) hnmR
  exact ⟨hinv.trans ht.1, ht.2.trans hnmR⟩

private lemma iUnion_rieszHeatCutoffSet : (⋃ n, rieszHeatCutoffSet n) = Ioi (0 : ℝ) := by
  ext t
  simp only [mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) hn.1
  · intro ht
    have hl : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < t :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds ht)
    have hR : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hu : ∀ᶠ n : ℕ in atTop, t < (n : ℝ) + 1 := hR.eventually (eventually_gt_atTop t)
    obtain ⟨n, hn⟩ := (hl.and hu).exists
    exact ⟨n, hn.1.le, hn.2.le⟩

/-- The explicit source cutoffs εₙ=1/(n+1), Rₙ=n+1 exhaust positive time. -/
theorem tendsto_rieszHeatCutoffMultiplier {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => rieszHeatCutoffMultiplier (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) q)
      atTop (𝓝 q⁻¹) := by
  have hi : IntegrableOn (rieszHeatScalarIntegrand q) (⋃ n, rieszHeatCutoffSet n) volume := by
    rw [iUnion_rieszHeatCutoffSet]
    exact integrableOn_rieszHeatScalarIntegrand hq
  have ht := tendsto_setIntegral_of_monotone (s := rieszHeatCutoffSet)
    (fun n => (show MeasurableSet (rieszHeatCutoffSet n) from measurableSet_Icc))
    monotone_rieszHeatCutoffSet hi
  have hn := (tendsto_const_nhds (x := 1 / Real.sqrt Real.pi)).mul ht
  change Tendsto (fun n : ℕ => (1 / Real.sqrt Real.pi) *
    ∫ t in rieszHeatCutoffSet n, rieszHeatScalarIntegrand q t) atTop
    (𝓝 ((1 / Real.sqrt Real.pi) *
      ∫ t in ⋃ n, rieszHeatCutoffSet n, rieszHeatScalarIntegrand q t)) at hn
  rw [iUnion_rieszHeatCutoffSet, integral_rieszHeatScalarIntegrand hq] at hn
  simpa only [rieszHeatCutoffMultiplier, rieszHeatCutoffSet] using hn

end Spatial.Analysis

namespace MeasureTheory

/-- The actual positive-time cutoffs used by both the spatial heat and frequency
multiplier limits. This reuses the already proved monotonicity and exact union. -/
theorem tendsto_setIntegral_positiveTimeCutoff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ → E) (hF : IntegrableOn F (Set.Ioi (0 : ℝ)) volume) :
    Filter.Tendsto (fun n : ℕ =>
      ∫ t in Set.Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1), F t)
      Filter.atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), F t)) := by
  have hi : IntegrableOn F (⋃ n : ℕ, Spatial.Analysis.rieszHeatCutoffSet n) volume := by
    rw [Spatial.Analysis.iUnion_rieszHeatCutoffSet]
    exact hF
  have ht : Filter.Tendsto
      (fun n : ℕ => ∫ t in Spatial.Analysis.rieszHeatCutoffSet n, F t)
      Filter.atTop (𝓝 (∫ t in ⋃ n : ℕ, Spatial.Analysis.rieszHeatCutoffSet n, F t)) :=
    tendsto_setIntegral_of_monotone
      (s := Spatial.Analysis.rieszHeatCutoffSet) (fun _ => measurableSet_Icc)
      Spatial.Analysis.monotone_rieszHeatCutoffSet hi
  rw [Spatial.Analysis.iUnion_rieszHeatCutoffSet] at ht
  simpa only [Spatial.Analysis.rieszHeatCutoffSet] using ht

end MeasureTheory
