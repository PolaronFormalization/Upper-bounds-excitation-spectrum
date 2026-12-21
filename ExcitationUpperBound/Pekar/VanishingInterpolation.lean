import ExcitationUpperBound.Pekar.Functional.Functional
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The specialized exponent step in Pekar nonvanishing: bounded L² and
vanishing L^(10/3) imply vanishing L^(12/5), hence vanishing attraction. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

private lemma tenThirds_ofReal : ENNReal.ofReal (10 / 3 : ℝ) = (10 / 3 : ENNReal) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num
private lemma twelveFifths_ofReal : ENNReal.ofReal (12 / 5 : ℝ) = (12 / 5 : ENNReal) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num
private lemma sixFifths_ofReal : ENNReal.ofReal (6 / 5 : ℝ) = (6 / 5 : ENNReal) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

private local instance : Fact (1 ≤ (12 / 5 : ENNReal)) := ⟨by
  rw [← twelveFifths_ofReal]
  simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 12 / 5 by norm_num)⟩
private local instance : Fact (1 ≤ (6 / 5 : ENNReal)) := ⟨by
  rw [← sixFifths_ofReal]
  simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 6 / 5 by norm_num)⟩

private local instance : ENNReal.HolderTriple (ENNReal.ofReal (24 / 7 : ℝ))
    (ENNReal.ofReal (8 : ℝ)) (ENNReal.ofReal (12 / 5 : ℝ)) := ⟨by
  rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 24 / 7),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 8),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 12 / 5),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num⟩

private lemma twelveFifths_enorm_interpolation (u : SobolevWeakSpace 1) :
    eLpNorm (u.val (SobolevMultiIndex.zero 1)) (12 / 5) volume ≤
      eLpNorm (u.val (SobolevMultiIndex.zero 1)) 2 volume ^ (7 / 12 : ℝ) *
        eLpNorm (u.val (SobolevMultiIndex.zero 1)) (10 / 3) volume ^ (5 / 12 : ℝ) := by
  let f := u.val (SobolevMultiIndex.zero 1)
  have hf := Lp.aestronglyMeasurable f
  have hh := eLpNorm_smul_le_mul_eLpNorm_of_pos
    (μ := (volume : Measure E)) (p := ENNReal.ofReal (24 / 7 : ℝ))
    (q := ENNReal.ofReal (8 : ℝ)) (r := ENNReal.ofReal (12 / 5 : ℝ))
    (φ := fun x => ‖f x‖ ^ (7 / 12 : ℝ))
    (f := fun x => ‖f x‖ ^ (5 / 12 : ℝ)) (by positivity)
  simp only [Pi.smul_def'] at hh
  have he : (fun x => (‖f x‖ ^ (7 / 12 : ℝ)) • (‖f x‖ ^ (5 / 12 : ℝ))) =
      (fun x => ‖f x‖) := by
    funext x
    change ‖f x‖ ^ (7 / 12 : ℝ) * ‖f x‖ ^ (5 / 12 : ℝ) = ‖f x‖
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
    norm_num
  rw [he, twelveFifths_ofReal, eLpNorm_norm _ hf,
    eLpNorm_norm_rpow _ hf (by norm_num), eLpNorm_norm_rpow _ hf (by norm_num)] at hh
  have hp : ENNReal.ofReal (24 / 7 : ℝ) * ENNReal.ofReal (7 / 12 : ℝ) = 2 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hq : ENNReal.ofReal (8 : ℝ) * ENNReal.ofReal (5 / 12 : ℝ) = (10 / 3 : ENNReal) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    convert tenThirds_ofReal using 1 <;> norm_num
  simpa only [hp, hq] using hh

theorem pekar_memLp_twelveFifths_of_tenThirds (u : SobolevWeakSpace 1)
    (h10 : MemLp (u.val (SobolevMultiIndex.zero 1)) (10 / 3) volume) :
    MemLp (u.val (SobolevMultiIndex.zero 1)) (12 / 5) volume := by
  apply lt_of_le_of_lt (twelveFifths_enorm_interpolation u)
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (Lp.memLp _).eLpNorm_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h10.eLpNorm_ne_top)

/-- This is the single specialized interpolation estimate needed here. -/
theorem pekar_twelveFifths_interpolation (u : SobolevWeakSpace 1)
    (h10 : MemLp (u.val (SobolevMultiIndex.zero 1)) (10 / 3) volume) :
    lpNorm (u.val (SobolevMultiIndex.zero 1)) (12 / 5) volume ≤
      ‖u.val (SobolevMultiIndex.zero 1)‖ ^ (7 / 12 : ℝ) *
        lpNorm (u.val (SobolevMultiIndex.zero 1)) (10 / 3) volume ^ (5 / 12 : ℝ) := by
  have ht : eLpNorm (u.val (SobolevMultiIndex.zero 1)) 2 volume ^ (7 / 12 : ℝ) *
      eLpNorm (u.val (SobolevMultiIndex.zero 1)) (10 / 3) volume ^ (5 / 12 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (Lp.memLp _).eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h10.eLpNorm_ne_top)
  have h := ENNReal.toReal_mono ht (twelveFifths_enorm_interpolation u)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← Lp.norm_def] at h
  exact h

/-- The actual squared-modulus density has the square of the L^(12/5) norm. -/
lemma pekar_density_sixFifths_norm (u : SobolevWeakSpace 1) :
    lpNorm (sobolevCoulombDensity u) (6 / 5) volume =
      lpNorm (u.val (SobolevMultiIndex.zero 1)) (12 / 5) volume ^ 2 := by
  have h := eLpNorm_norm_rpow (p := (6 / 5 : ENNReal))
    (u.val (SobolevMultiIndex.zero 1)) (Lp.aestronglyMeasurable _) (by norm_num : (0 : ℝ) < 2)
  have hp : (6 / 5 : ENNReal) * ENNReal.ofReal (2 : ℝ) = (12 / 5 : ENNReal) := by
    rw [← sixFifths_ofReal, ← ENNReal.ofReal_mul (by norm_num)]
    convert twelveFifths_ofReal using 1 <;> norm_num
  rw [hp] at h
  simp only [Real.rpow_two] at h
  have hr := congrArg ENNReal.toReal h
  rw [← ENNReal.toReal_rpow, Real.rpow_two] at hr
  exact hr

lemma pekarDensityField_norm_le_twelveFifths (u : SobolevWeakSpace 1) :
    ‖pekarDensityField u‖ ≤ (4 / Real.sqrt 3) *
      lpNorm (u.val (SobolevMultiIndex.zero 1)) (12 / 5) volume ^ 2 := by
  let ρ := sobolevCoulombDensity u
  have hρ := sobolevCoulombDensity_memLp_sixFifths u
  have he : eLpNorm (fun x => (ρ x : ℂ)) (6 / 5) volume = eLpNorm ρ (6 / 5) volume :=
    eLpNorm_congr_norm_ae hρ.ofReal.aestronglyMeasurable hρ.aestronglyMeasurable
      (Eventually.of_forall fun x => by simp)
  have h := rieszDualSobolevOperator_norm_le
    (hρ.ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ)))
  change ‖pekarDensityField u‖ ≤ (4 / Real.sqrt 3) *
    ‖(hρ.ofReal (K := ℂ)).toLp (fun x => (ρ x : ℂ))‖ at h
  rw [Lp.norm_toLp, he] at h
  change ‖pekarDensityField u‖ ≤ (4 / Real.sqrt 3) * lpNorm (sobolevCoulombDensity u) (6 / 5) volume at h
  rwa [pekar_density_sixFifths_norm] at h

/-- Norm-zero passage for the same actual zeroth classes and density fields. -/
theorem pekar_vanishing_interpolation (u : ℕ → SobolevWeakSpace 1) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ n, ‖(u n).val (SobolevMultiIndex.zero 1)‖ ≤ B)
    (h10 : ∀ n, MemLp ((u n).val (SobolevMultiIndex.zero 1)) (10 / 3) volume)
    (ht : Tendsto (fun n => lpNorm ((u n).val (SobolevMultiIndex.zero 1)) (10 / 3) volume)
      atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm ((u n).val (SobolevMultiIndex.zero 1)) (12 / 5) volume) atTop (𝓝 0) ∧
      Tendsto (fun n => ‖pekarDensityField (u n)‖ ^ 2) atTop (𝓝 0) := by
  have hr : Tendsto (fun n => lpNorm ((u n).val (SobolevMultiIndex.zero 1)) (10 / 3) volume ^
      (5 / 12 : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 12)).tendsto 0).comp ht
  have htwelve : Tendsto (fun n => lpNorm ((u n).val (SobolevMultiIndex.zero 1)) (12 / 5) volume)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => lpNorm_nonneg) (fun n =>
      (pekar_twelveFifths_interpolation (u n) (h10 n)).trans
        (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hb n) (by norm_num))
          (Real.rpow_nonneg lpNorm_nonneg (5 / 12 : ℝ))))
    simpa using (tendsto_const_nhds (x := B ^ (7 / 12 : ℝ))).mul hr
  refine ⟨htwelve, ?_⟩
  have hfield : Tendsto (fun n => ‖pekarDensityField (u n)‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => pekarDensityField_norm_le_twelveFifths (u n))
    simpa using (tendsto_const_nhds (x := 4 / Real.sqrt 3)).mul (htwelve.pow 2)
  simpa using hfield.pow 2

/-- The L^(12/5) conclusion is a norm statement about canonical Lp classes. -/
theorem pekar_vanishing_twelveFifths_classes (u : ℕ → SobolevWeakSpace 1) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ n, ‖(u n).val (SobolevMultiIndex.zero 1)‖ ≤ B)
    (h10 : ∀ n, MemLp ((u n).val (SobolevMultiIndex.zero 1)) (10 / 3) volume)
    (ht : Tendsto (fun n => lpNorm ((u n).val (SobolevMultiIndex.zero 1)) (10 / 3) volume)
      atTop (𝓝 0)) :
    Tendsto (fun n => ‖(pekar_memLp_twelveFifths_of_tenThirds (u n) (h10 n)).toLp
      ((u n).val (SobolevMultiIndex.zero 1))‖) atTop (𝓝 0) := by
  simpa only [Lp.norm_toLp, toReal_eLpNorm] using
    (pekar_vanishing_interpolation u hB hb h10 ht).1

end Spatial.Analysis
