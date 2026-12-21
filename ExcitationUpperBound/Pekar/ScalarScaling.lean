import ExcitationUpperBound.Pekar.Functional.Functional

/-! Exact real-amplitude scaling of the original Pekar density field,
including the zero scalar. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Spatial.Analysis

private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

lemma sobolevCoulombDensity_real_smul_ae (c : ℝ) (u : SobolevWeakSpace 1) :
    sobolevCoulombDensity (c • u) =ᵐ[volume]
      (fun x => c ^ 2 * sobolevCoulombDensity u x) := by
  filter_upwards [Lp.coeFn_smul c (u.val (SobolevMultiIndex.zero 1))] with x hx
  change (c • u).val (SobolevMultiIndex.zero 1) x = c • u.val (SobolevMultiIndex.zero 1) x at hx
  change ‖(c • u).val (SobolevMultiIndex.zero 1) x‖ ^ 2 =
    c ^ 2 * ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ 2
  rw [hx]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The actual field scales quadratically, by genuine linearity of the
existing dual Riesz operator on the canonical L^(6/5) density classes. -/
theorem pekarDensityField_real_smul (c : ℝ) (u : SobolevWeakSpace 1) :
    pekarDensityField (c • u) = ((c ^ 2 : ℝ) : ℂ) • pekarDensityField u := by
  let hA := (sobolevCoulombDensity_memLp_sixFifths (c • u)).ofReal (K := ℂ)
  let hB := (sobolevCoulombDensity_memLp_sixFifths u).ofReal (K := ℂ)
  have he : hA.toLp (fun x => (sobolevCoulombDensity (c • u) x : ℂ)) =
      ((c ^ 2 : ℝ) : ℂ) • hB.toLp (fun x => (sobolevCoulombDensity u x : ℂ)) := by
    apply Lp.ext
    filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp,
      sobolevCoulombDensity_real_smul_ae c u,
      Lp.coeFn_smul ((c ^ 2 : ℝ) : ℂ)
        (hB.toLp (fun x => (sobolevCoulombDensity u x : ℂ)))] with x hA hB hρ hs
    simp only [Pi.smul_apply] at hs
    have hc : (sobolevCoulombDensity (c • u) x : ℂ) =
        ((c ^ 2 : ℝ) : ℂ) • (sobolevCoulombDensity u x : ℂ) := by
      rw [hρ, Complex.ofReal_mul, smul_eq_mul]
    exact hA.trans (hc.trans
      ((congrArg (fun z : ℂ => ((c ^ 2 : ℝ) : ℂ) • z) hB).symm.trans hs.symm))
  change rieszDualSobolevOperator (hA.toLp (fun x => (sobolevCoulombDensity (c • u) x : ℂ))) =
    ((c ^ 2 : ℝ) : ℂ) •
      rieszDualSobolevOperator (hB.toLp (fun x => (sobolevCoulombDensity u x : ℂ)))
  rw [he, map_smul]

theorem pekarDensityField_real_smul_norm_sq (c : ℝ) (u : SobolevWeakSpace 1) :
    ‖pekarDensityField (c • u)‖ ^ 2 = c ^ 4 * ‖pekarDensityField u‖ ^ 2 := by
  rw [pekarDensityField_real_smul, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg c)]
  ring

theorem sobolevGradientNorm_real_smul_sq (c : ℝ) (u : SobolevWeakSpace 1) :
    sobolevGradientNorm (c • u) ^ 2 = c ^ 2 * sobolevGradientNorm u ^ 2 := by
  have hn (v : SobolevWeakSpace 1) : sobolevGradientNorm v ^ 2 =
      ∑ j : Fin 3, ‖v.val (sobolevFirstIndex j)‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [hn, hn]
  change (∑ j : Fin 3, ‖c • u.val (sobolevFirstIndex j)‖ ^ 2) =
    c ^ 2 * ∑ j : Fin 3, ‖u.val (sobolevFirstIndex j)‖ ^ 2
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Finset.mul_sum]

theorem pekarElectronEnergy_real_smul (c : ℝ) (u : SobolevWeakSpace 1) :
    pekarElectronEnergy (c • u) = c ^ 2 * sobolevGradientNorm u ^ 2 -
      c ^ 4 * ‖pekarDensityField u‖ ^ 2 := by
  unfold pekarElectronEnergy
  rw [sobolevGradientNorm_real_smul_sq, pekarDensityField_real_smul_norm_sq]

end Spatial.Analysis
