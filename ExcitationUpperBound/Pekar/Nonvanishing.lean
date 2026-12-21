import ExcitationUpperBound.Pekar.GlobalVanishing
import ExcitationUpperBound.Pekar.VanishingInterpolation
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Actual nonvanishing and extraction of genuine lattice cubes, without
assuming that a supremum of cube masses is attained. -/
noncomputable section
open MeasureTheory Filter Set
open Classical
open scoped Topology ENNReal NNReal
namespace Spatial.Analysis

private lemma tenThirds_coe : ((10 / 3 : ℝ≥0) : ℝ≥0∞) = (10 / 3 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (3 : ℝ≥0) ≠ 0)]
  norm_num
private lemma tenThirds_ne_zero : (10 / 3 : ℝ≥0∞) ≠ 0 := by
  rw [← tenThirds_coe]
  exact_mod_cast (show (10 / 3 : ℝ≥0) ≠ 0 by norm_num)
private lemma tenThirds_ne_top : (10 / 3 : ℝ≥0∞) ≠ ⊤ := by
  rw [← tenThirds_coe]
  exact ENNReal.coe_ne_top
private lemma tenThirds_toReal : (10 / 3 : ℝ≥0∞).toReal = (10 / 3 : ℝ) := by norm_num

theorem pekar_memLp_tenThirds (u : SobolevWeakSpace 1) :
    MemLp (u.val (SobolevMultiIndex.zero 1)) (10 / 3) volume := by
  apply (integrable_norm_rpow_iff (Lp.aestronglyMeasurable _) tenThirds_ne_zero tenThirds_ne_top).mp
  simpa only [tenThirds_toReal] using integrable_sobolev_tenThirds u

lemma pekar_tenThirds_norm_of_moment_tendsto_zero (u : ℕ → SobolevWeakSpace 1)
    (ht : Tendsto (fun k => ∫ x, ‖(u k).val (SobolevMultiIndex.zero 1) x‖ ^ (10 / 3 : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun k => lpNorm ((u k).val (SobolevMultiIndex.zero 1)) (10 / 3) volume)
      atTop (𝓝 0) := by
  have he (k : ℕ) : lpNorm ((u k).val (SobolevMultiIndex.zero 1)) (10 / 3) volume =
      (∫ x, ‖(u k).val (SobolevMultiIndex.zero 1) x‖ ^ (10 / 3 : ℝ)) ^ (3 / 10 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal tenThirds_ne_zero tenThirds_ne_top
      (Lp.aestronglyMeasurable _), tenThirds_toReal]
    norm_num
  have h := ht.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 10))
  simpa only [he, Real.zero_rpow (by norm_num : (3 / 10 : ℝ) ≠ 0)] using h

/-- The full source norm and attraction conclusions from actual cube-mass bounds. -/
theorem pekar_vanishing_of_cube_bounds
    (u : ℕ → SobolevWeakSpace 1) (B : ℝ) (hb : ∀ k, ‖u k‖ ≤ B)
    (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k) (ht : Tendsto M atTop (𝓝 0))
    (hmass : ∀ k a, (∫ x in pekarLatticeCube a,
      ‖(u k).val (SobolevMultiIndex.zero 1) x‖ ^ 2) ≤ M k) :
    (∀ k, MemLp ((u k).val (SobolevMultiIndex.zero 1)) (12 / 5) volume) ∧
      Tendsto (fun k => lpNorm ((u k).val (SobolevMultiIndex.zero 1)) (12 / 5) volume)
        atTop (𝓝 0) ∧
      Tendsto (fun k => ‖pekarDensityField (u k)‖ ^ 2) atTop (𝓝 0) := by
  have hB : 0 ≤ B := (norm_nonneg (u 0)).trans (hb 0)
  let L := sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)
  have hbound (k : ℕ) : ‖(u k).val (SobolevMultiIndex.zero 1)‖ ≤ ‖L‖ * B :=
    (L.le_opNorm (u k)).trans
      (mul_le_mul_of_nonneg_left (hb k) (ContinuousLinearMap.opNorm_nonneg L))
  have h10 := pekar_tenThirds_norm_of_moment_tendsto_zero u
    (pekar_tenThirds_moment_tendsto_zero u B hb M hM ht hmass)
  refine ⟨fun k => pekar_memLp_twelveFifths_of_tenThirds (u k) (pekar_memLp_tenThirds (u k)), ?_⟩
  exact pekar_vanishing_interpolation u
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg L) hB) hbound
    (fun k => pekar_memLp_tenThirds (u k)) h10

theorem pekar_negative_limit_not_vanishing
    (u : ℕ → SobolevWeakSpace 1) (B : ℝ) (hb : ∀ k, ‖u k‖ ≤ B)
    {e : ℝ} (he : e < 0)
    (hE : Tendsto (fun k => pekarElectronEnergy (u k)) atTop (𝓝 e))
    (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k) (ht : Tendsto M atTop (𝓝 0))
    (hmass : ∀ k a, (∫ x in pekarLatticeCube a,
      ‖(u k).val (SobolevMultiIndex.zero 1) x‖ ^ 2) ≤ M k) : False := by
  have hD := (pekar_vanishing_of_cube_bounds u B hb M hM ht hmass).2.2
  have hnon : ∀ᶠ k in atTop, 0 ≤ pekarElectronEnergy (u k) + ‖pekarDensityField (u k)‖ ^ 2 :=
    Eventually.of_forall (fun k => by
      unfold pekarElectronEnergy
      nlinarith [sq_nonneg (sobolevGradientNorm (u k))])
  have hge := ge_of_tendsto (hE.add hD) hnon
  have he0 : 0 ≤ e := by simpa only [add_zero] using hge
  exact (not_lt_of_ge he0) he

/-- Negative limiting energy in a bounded actual H¹ sequence produces actual
unit lattice cubes carrying a fixed positive mass along a strict subsequence. -/
theorem exists_pekar_nonvanishing_cubes
    (u : ℕ → SobolevWeakSpace 1) (B : ℝ) (hb : ∀ k, ‖u k‖ ≤ B)
    {e : ℝ} (he : e < 0)
    (hE : Tendsto (fun k => pekarElectronEnergy (u k)) atTop (𝓝 e)) :
    ∃ η : ℝ, 0 < η ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ a : ℕ → (Fin 3 → ℤ), ∀ k,
        η ≤ ∫ x in pekarLatticeCube (a k), ‖(u (σ k)).val (SobolevMultiIndex.zero 1) x‖ ^ 2 := by
  have hex : ∃ η : ℝ, 0 < η ∧ ∃ᶠ k in atTop, ∃ a : Fin 3 → ℤ,
      η ≤ ∫ x in pekarLatticeCube a, ‖(u k).val (SobolevMultiIndex.zero 1) x‖ ^ 2 := by
    by_contra hno
    have hsmall (n : ℕ) : ∀ᶠ k in atTop, ∀ a : Fin 3 → ℤ,
        (∫ x in pekarLatticeCube a, ‖(u k).val (SobolevMultiIndex.zero 1) x‖ ^ 2) <
          1 / ((n : ℝ) + 1) := by
      have hnf : ¬ ∃ᶠ k in atTop, ∃ a : Fin 3 → ℤ,
          1 / ((n : ℝ) + 1) ≤ ∫ x in pekarLatticeCube a,
            ‖(u k).val (SobolevMultiIndex.zero 1) x‖ ^ 2 :=
        fun h => hno ⟨1 / ((n : ℝ) + 1), by positivity, h⟩
      exact (not_frequently.mp hnf).mono (fun k hk a => lt_of_not_ge (fun ha => hk ⟨a, ha⟩))
    have hchoose (n : ℕ) : ∃ k : ℕ, (∀ a : Fin 3 → ℤ,
        (∫ x in pekarLatticeCube a, ‖(u k).val (SobolevMultiIndex.zero 1) x‖ ^ 2) <
          1 / ((n : ℝ) + 1)) ∧ n ≤ k :=
      ((hsmall n).and (eventually_ge_atTop n)).exists
    choose τ hτ hge using hchoose
    have htau : Tendsto τ atTop atTop := tendsto_atTop_mono hge tendsto_id
    exact pekar_negative_limit_not_vanishing (fun k => u (τ k)) B (fun k => hb (τ k)) he
      (hE.comp htau) (fun n => 1 / ((n : ℝ) + 1)) (fun n => by positivity)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun k a => (hτ k a).le)
  obtain ⟨η, hη, hf⟩ := hex
  obtain ⟨σ, hσ, hc⟩ := extraction_of_frequently_atTop hf
  choose a ha using hc
  exact ⟨η, hη, σ, hσ, a, ha⟩

end Spatial.Analysis
