import ExcitationUpperBound.Pekar.Functional.Functional
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneIndices

/-! Specialized Hölder interpolation and coercivity for the actual Pekar functional.
No additional electron or density carrier is introduced. -/
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace Spatial.Analysis

private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma sixFifths_ofReal : ENNReal.ofReal (6 / 5 : ℝ) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_ofReal]
  simpa only [ENNReal.ofReal_one] using
    (ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

private local instance : ENNReal.HolderTriple
    (ENNReal.ofReal (4 / 3 : ℝ)) (ENNReal.ofReal (12 : ℝ))
    (ENNReal.ofReal (6 / 5 : ℝ)) := ⟨by
  rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 12),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 6 / 5),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num⟩

/-- The source's specialized Hölder estimate, with the density norm squared.
The factors are |u|^(3/2) in L^(4/3) and |u|^(1/2) in L^12. -/
theorem sobolevDensity_norm_sq_le (u : SobolevWeakSpace 1) :
    (eLpNorm (sobolevCoulombDensity u) (6 / 5) volume).toReal ^ 2 ≤
      ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 3 * ‖sobolevToLpSix u‖ := by
  let f := u.val (SobolevMultiIndex.zero 1)
  have hf := Lp.aestronglyMeasurable f
  have hh := eLpNorm_smul_le_mul_eLpNorm_of_pos
    (μ := (volume : Measure Spatial.EuclideanSpace3))
    (p := ENNReal.ofReal (4 / 3 : ℝ)) (q := ENNReal.ofReal (12 : ℝ))
    (r := ENNReal.ofReal (6 / 5 : ℝ))
    (φ := fun x => ‖f x‖ ^ (3 / 2 : ℝ))
    (f := fun x => ‖f x‖ ^ (1 / 2 : ℝ)) (by positivity)
  have hfun : (fun x => (‖f x‖ ^ (3 / 2 : ℝ)) • (‖f x‖ ^ (1 / 2 : ℝ))) =
      sobolevCoulombDensity u := by
    funext x
    change ‖f x‖ ^ (3 / 2 : ℝ) * ‖f x‖ ^ (1 / 2 : ℝ) = ‖f x‖ ^ (2 : ℕ)
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
    norm_num
  simp only [Pi.smul_def'] at hh
  rw [hfun, sixFifths_ofReal, eLpNorm_norm_rpow _ hf (by norm_num),
    eLpNorm_norm_rpow _ hf (by norm_num)] at hh
  have hp : ENNReal.ofReal (4 / 3 : ℝ) * ENNReal.ofReal (3 / 2 : ℝ) = 2 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hq : ENNReal.ofReal (12 : ℝ) * ENNReal.ofReal (1 / 2 : ℝ) = 6 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [hp, hq] at hh
  have ht : eLpNorm f 2 volume ^ (3 / 2 : ℝ) *
      eLpNorm f 6 volume ^ (1 / 2 : ℝ) ≠ ⊤ := by
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (Lp.memLp f).eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (sobolev_memLp_six u).eLpNorm_ne_top)
  have hr := ENNReal.toReal_mono ht hh
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← Lp.norm_def f] at hr
  have hsix : (eLpNorm f 6 volume).toReal = ‖sobolevToLpSix u‖ := by
    rw [sobolevToLpSix, Lp.norm_toLp]
  rw [hsix] at hr
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2
  rw [mul_pow, ← Real.rpow_mul_natCast (norm_nonneg f),
    ← Real.rpow_mul_natCast (norm_nonneg (sobolevToLpSix u))] at hsq
  norm_num at hsq
  exact hsq

/-- A universal, explicit positive coefficient in the Pekar density estimate. -/
def pekarCoercivityConstant : ℝ := (4 / Real.sqrt 3) ^ 3

lemma pekarCoercivityConstant_pos : 0 < pekarCoercivityConstant := by
  unfold pekarCoercivityConstant
  positivity

theorem pekarDensityField_norm_sq_le (u : SobolevWeakSpace 1) :
    ‖pekarDensityField u‖ ^ 2 ≤ pekarCoercivityConstant *
      ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 3 * sobolevGradientNorm u := by
  let ρ := sobolevCoulombDensity u
  have hρ := sobolevCoulombDensity_memLp_sixFifths u
  have he : eLpNorm (fun x => (ρ x : ℂ)) (6 / 5) volume =
      eLpNorm ρ (6 / 5) volume :=
    eLpNorm_congr_norm_ae hρ.ofReal.aestronglyMeasurable hρ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simp)
  have hb := rieszDualSobolevOperator_norm_le
    (hρ.ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ)))
  change ‖pekarDensityField u‖ ≤ (4 / Real.sqrt 3) *
    ‖(hρ.ofReal (K := ℂ)).toLp (fun x => (ρ x : ℂ))‖ at hb
  rw [Lp.norm_toLp, he] at hb
  have hb2 := pow_le_pow_left₀ (norm_nonneg (pekarDensityField u)) hb 2
  rw [mul_pow] at hb2
  have hi := sobolevDensity_norm_sq_le u
  have hs := sobolevToLpSix_norm_le u
  calc
    ‖pekarDensityField u‖ ^ 2 ≤ (4 / Real.sqrt 3) ^ 2 *
        (eLpNorm ρ (6 / 5) volume).toReal ^ 2 := hb2
    _ ≤ (4 / Real.sqrt 3) ^ 2 *
        (‖u.val (SobolevMultiIndex.zero 1)‖ ^ 3 * ‖sobolevToLpSix u‖) :=
      mul_le_mul_of_nonneg_left hi (sq_nonneg _)
    _ ≤ (4 / Real.sqrt 3) ^ 2 *
        (‖u.val (SobolevMultiIndex.zero 1)‖ ^ 3 *
          ((4 / Real.sqrt 3) * sobolevGradientNorm u)) := by
      gcongr
    _ = _ := by unfold pekarCoercivityConstant; ring

/-- Completing the square gives the fixed-mass lower bound. -/
theorem pekarElectronEnergy_lower_bound (u : SobolevWeakSpace 1) :
    -(pekarCoercivityConstant ^ 2 / 4) *
      ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 6 ≤ pekarElectronEnergy u := by
  have hd := pekarDensityField_norm_sq_le u
  have hs := sq_nonneg (sobolevGradientNorm u -
    pekarCoercivityConstant * ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 3 / 2)
  unfold pekarElectronEnergy
  nlinarith [hs]

/-- At fixed mass, an upper energy bound controls the original H¹ norm. -/
theorem pekar_sobolev_norm_sq_le (u : SobolevWeakSpace 1) :
    ‖u‖ ^ 2 ≤ ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 +
      2 * pekarElectronEnergy u + pekarCoercivityConstant ^ 2 *
        ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 6 := by
  have hd := pekarDensityField_norm_sq_le u
  have hs := sq_nonneg (sobolevGradientNorm u -
    pekarCoercivityConstant * ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 3)
  rw [sobolevOrderOne_norm_sq]
  unfold pekarElectronEnergy
  nlinarith [hs]

end Spatial.Analysis
