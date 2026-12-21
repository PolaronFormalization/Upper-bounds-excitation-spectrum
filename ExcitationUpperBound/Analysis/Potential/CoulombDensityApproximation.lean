import ExcitationUpperBound.Analysis.SimultaneousLpApproximation
import ExcitationUpperBound.Analysis.CompactTestProfiles
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! One real compact-test sequence for the three density exponents. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Spatial.Analysis

private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩
private lemma sixFifths_ne_top : (6 / 5 : ℝ≥0∞) ≠ ⊤ := by
  rw [← sixFifths_coe]
  exact ENNReal.coe_ne_top

/-- The elementary small/large norm split needs no interpolation theorem. -/
theorem memLp_sixFifths_of_one_three {ρ : Spatial.EuclideanSpace3 → ℝ}
    (h1 : MemLp ρ 1 volume) (h3 : MemLp ρ 3 volume) :
    MemLp ρ (6 / 5) volume := by
  have hi1 : Integrable (fun x => ‖ρ x‖) volume :=
    (memLp_one_iff_integrable.mp h1).norm
  have hi3 : Integrable (fun x => ‖ρ x‖ ^ (3 : ℕ)) volume :=
    h3.integrable_norm_pow (by norm_num)
  apply (integrable_norm_rpow_iff h1.aestronglyMeasurable (by norm_num) sixFifths_ne_top).mp
  have hpow : (6 / 5 : ℝ≥0∞).toReal = (6 / 5 : ℝ) := by norm_num
  rw [hpow]
  apply (hi1.add hi3).mono'
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 6 / 5)).comp_aestronglyMeasurable
      h1.aestronglyMeasurable.norm)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  change ‖ρ x‖ ^ (6 / 5 : ℝ) ≤ ‖ρ x‖ + ‖ρ x‖ ^ (3 : ℕ)
  by_cases hx : ‖ρ x‖ ≤ 1
  · have h := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (ρ x)) hx
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 6 / 5)
    rw [Real.rpow_one] at h
    exact h.trans (le_add_of_nonneg_right (pow_nonneg (norm_nonneg (ρ x)) 3))
  · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx)
      (by norm_num : (6 / 5 : ℝ) ≤ 3)
    have h' : ‖ρ x‖ ^ (6 / 5 : ℝ) ≤ ‖ρ x‖ ^ (3 : ℕ) := by
      simpa only [Real.rpow_ofNat] using h
    exact h'.trans (le_add_of_nonneg_left (norm_nonneg (ρ x)))

private def realTestProjection (φ : CompactSchwartzTest) : CompactSchwartzTest :=
  CompactSchwartzTest.ofRealFunction (fun x => (φ.val x).re)
    (Complex.reCLM.contDiff.comp (φ.val.smooth (⊤ : ℕ∞)))
    (φ.property.comp_left (g := Complex.re) (by simp))

private def realProjectionCLM : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

private lemma toLp_realTestProjection (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (φ : CompactSchwartzTest) :
    CompactSchwartzTest.toLp p (realTestProjection φ) =
      realProjectionCLM.compLpL p volume (CompactSchwartzTest.toLp p φ) := by
  apply Lp.ext
  filter_upwards [CompactSchwartzTest.toLp_ae p (realTestProjection φ),
    realProjectionCLM.coeFn_compLpL (p := p) (μ := volume) (CompactSchwartzTest.toLp p φ),
    CompactSchwartzTest.toLp_ae p φ] with x hr hc hφ
  rw [hr, hc, hφ]
  rfl

/-- Real projection preserves a common finite-family approximation and its real target. -/
theorem exists_real_simultaneous_compactSchwartzTest_approximation
    {ι : Type*} [Fintype ι] (p : ι → ℝ≥0∞) [∀ i, Fact (1 ≤ p i)]
    (hp : ∀ i, p i ≠ ⊤) (ρ : Spatial.EuclideanSpace3 → ℝ)
    (hρ : ∀ i, MemLp ρ (p i) volume) :
    ∃ f : ℕ → CompactSchwartzTest,
      (∀ n x, ((f n).val x).im = 0) ∧ ∀ i,
      Tendsto (fun n => CompactSchwartzTest.toLp (p i) (f n)) atTop
        (𝓝 ((hρ i).ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ)))) := by
  obtain ⟨f, hf⟩ := exists_simultaneous_compactSchwartzTest_approximation p hp
    (fun x => (ρ x : ℂ)) (fun i => (hρ i).ofReal)
  refine ⟨fun n => realTestProjection (f n), ?_, ?_⟩
  · intro n x
    exact Complex.ofReal_im _
  · intro i
    have ht := (realProjectionCLM.compLpL (p i) volume).continuous.tendsto
      ((hρ i).ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ)))
    have hfix : realProjectionCLM.compLpL (p i) volume
        ((hρ i).ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ))) =
        ((hρ i).ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ))) := by
      apply Lp.ext
      filter_upwards [realProjectionCLM.coeFn_compLpL (p := p i) (μ := volume)
          ((hρ i).ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ))),
        ((hρ i).ofReal (K := ℂ)).coeFn_toLp] with x hc hx
      rw [hc]
      change (((hρ i).ofReal (K := ℂ)).toLp (fun x => (ρ x : ℂ))) x = (ρ x : ℂ) at hx
      change realProjectionCLM ((((hρ i).ofReal (K := ℂ)).toLp
        (fun x => (ρ x : ℂ))) x) =
          (((hρ i).ofReal (K := ℂ)).toLp (fun x => (ρ x : ℂ))) x
      rw [hx]
      simp [realProjectionCLM]
    simpa only [Function.comp_def, ← toLp_realTestProjection, hfix] using ht.comp (hf i)

/-- A single real-valued test sequence approximates a real Coulomb density in
L¹, L³ and L^(6/5), all with the same representative. -/
theorem exists_real_coulombDensity_approximation
    (ρ : Spatial.EuclideanSpace3 → ℝ) (h1 : MemLp ρ 1 volume)
    (h3 : MemLp ρ 3 volume) :
    ∃ f : ℕ → CompactSchwartzTest,
      (∀ n x, ((f n).val x).im = 0) ∧
      Tendsto (fun n => CompactSchwartzTest.toLp 1 (f n)) atTop
        (𝓝 (h1.ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ)))) ∧
      Tendsto (fun n => CompactSchwartzTest.toLp 3 (f n)) atTop
        (𝓝 (h3.ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ)))) ∧
      Tendsto (fun n => CompactSchwartzTest.toLp (6 / 5) (f n)) atTop
        (𝓝 ((memLp_sixFifths_of_one_three h1 h3).ofReal (K := ℂ)
          |>.toLp (fun x => (ρ x : ℂ)))) := by
  let p : Fin 3 → ℝ≥0∞ := ![1, 3, 6 / 5]
  haveI : ∀ i, Fact (1 ≤ p i) := by
    intro i
    fin_cases i <;> dsimp [p] <;> infer_instance
  have hp : ∀ i, p i ≠ ⊤ := by
    intro i
    fin_cases i
    · norm_num [p]
    · norm_num [p]
    · exact sixFifths_ne_top
  have hρ : ∀ i, MemLp ρ (p i) volume := by
    intro i
    fin_cases i
    · exact h1
    · exact h3
    · exact memLp_sixFifths_of_one_three h1 h3
  obtain ⟨f, hf, ht⟩ :=
    exists_real_simultaneous_compactSchwartzTest_approximation p hp ρ hρ
  exact ⟨f, hf, ht 0, ht 1, ht 2⟩

end Spatial.Analysis
