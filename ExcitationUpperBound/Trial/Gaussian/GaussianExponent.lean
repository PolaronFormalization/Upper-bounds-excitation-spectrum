import ExcitationUpperBound.Trial.Translation.TranslationPairings
import ExcitationUpperBound.Trial.Translation.TranslationSeparation
import ExcitationUpperBound.Trial.Momentum.MomentumDressing

/-!
# The concrete Pekar Gaussian exponent

The unsqueezed vacuum exponent is defined from the actual translation
defect. Its global lower bound and its fourth-order comparison with the
mass-normalized quadratic exponent are proved here.
-/

noncomputable section

namespace Spatial

open Analysis MeasureTheory
open scoped BigOperators InnerProductSpace

/-- The real autocorrelation of the actual centered Pekar field. -/
def pekarFieldAutocorrelation (y : Spatial.EuclideanSpace3) : ℝ :=
  (⟪pekarChosenField, lpTranslation 2 y pekarChosenField⟫_ℂ).re

theorem pekarFieldAutocorrelation_line_derivative (y : Spatial.EuclideanSpace3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => pekarFieldAutocorrelation (s • y))
      (-∑ j : Fin 3, y j * pekarDerivativeTranslationPairing j (t • y)) t := by
  let L : OnePhonon →L[ℝ] ℝ :=
    Complex.reCLM.comp ((innerSL ℂ (pekarDerivativeField [])).restrictScalars ℝ)
  have h := L.hasFDerivAt.comp_hasDerivAt t (pekarTranslationLine_hasDerivAt [] y t)
  change HasDerivAt
    (fun s => (⟪pekarDerivativeField [], lpTranslation 2 (s • y) (pekarDerivativeField [])⟫_ℂ).re)
    (⟪pekarDerivativeField [],
      -(∑ j : Fin 3, y j • lpTranslation 2 (t • y) (pekarDerivativeField [j]))⟫_ℂ).re t at h
  simp only [inner_neg_right, inner_sum, inner_smul_right_eq_smul, Complex.neg_re,
    Complex.re_sum, Complex.smul_re, smul_eq_mul] at h
  simpa only [pekarFieldAutocorrelation, pekarDerivativeTranslationPairing,
    pekarDerivativeField_nil] using h

/-- An exact fourth-order estimate for the actual translation defect.
It follows by integrating the concrete cubic derivative-pairing estimate. -/
theorem pekarTranslationDefect_quartic_remainder (y : Spatial.EuclideanSpace3) :
    |pekarTranslationDefect y - pekarFieldTranslationGramConstant * ‖y‖ ^ 2| ≤
      (2 * pekarTranslationPairingCubicConstant) * ‖y‖ ^ 4 := by
  let G := pekarFieldTranslationGramConstant
  let C := pekarTranslationPairingCubicConstant
  let F : ℝ → ℝ := fun t => pekarFieldAutocorrelation (t • y) + G / 2 * t ^ 2 * ‖y‖ ^ 2
  let D : ℝ → ℝ := fun t => -(∑ j : Fin 3, y j *
    (pekarDerivativeTranslationPairing j (t • y) - G * (t • y) j))
  have hsum (t : ℝ) : (∑ j : Fin 3, y j * (G * (t • y) j)) = G * t * ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hder (t : ℝ) : HasDerivAt F (D t) t := by
    have hp : HasDerivAt (fun s : ℝ => G / 2 * s ^ 2 * ‖y‖ ^ 2) (G * t * ‖y‖ ^ 2) t := by
      convert (((hasDerivAt_id t).fun_pow 2).const_mul (G / 2)).mul_const (‖y‖ ^ 2) using 1
      · funext s
        rfl
      · change G * t * ‖y‖ ^ 2 = G / 2 * ((2 : ℝ) * t ^ (2 - 1) * 1) * ‖y‖ ^ 2
        ring
    have h := (pekarFieldAutocorrelation_line_derivative y t).fun_add hp
    convert h using 1
    dsimp only [D]
    simp only [mul_sub, Finset.sum_sub_distrib, hsum]
    ring
  have hbound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) : ‖D t‖ ≤ C * ‖y‖ ^ 4 := by
    have hp := pekarDerivativeTranslationPairing_sum_remainder y (t • y)
    have hty : ‖t • y‖ ≤ ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    change |-(∑ j : Fin 3, y j *
      (pekarDerivativeTranslationPairing j (t • y) - G * (t • y) j))| ≤ _
    rw [abs_neg]
    calc
      _ ≤ C * ‖y‖ * ‖t • y‖ ^ 3 := hp
      _ ≤ C * ‖y‖ * ‖y‖ ^ 3 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hty 3)
          (mul_nonneg pekarTranslationPairingCubicConstant_nonneg (norm_nonneg _))
      _ = C * ‖y‖ ^ 4 := by ring
  have ht := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hder t).hasDerivWithinAt) hbound
  have hzero : pekarFieldAutocorrelation 0 = ‖pekarChosenField‖ ^ 2 := by
    rw [pekarFieldAutocorrelation, lpTranslation_zero]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hrem : |pekarFieldAutocorrelation y + G / 2 * ‖y‖ ^ 2 - ‖pekarChosenField‖ ^ 2| ≤ C * ‖y‖ ^ 4 := by
    simpa only [F, one_smul, zero_smul, one_pow, mul_one, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      mul_zero, zero_mul, add_zero, hzero, Real.norm_eq_abs] using ht
  have hn := norm_sub_sq (𝕜 := ℂ) pekarChosenField (lpTranslation 2 y pekarChosenField)
  rw [LinearIsometry.norm_map] at hn
  change pekarTranslationDefect y = ‖pekarChosenField‖ ^ 2 -
    2 * pekarFieldAutocorrelation y + ‖pekarChosenField‖ ^ 2 at hn
  have he : pekarTranslationDefect y - G * ‖y‖ ^ 2 =
      -2 * (pekarFieldAutocorrelation y + G / 2 * ‖y‖ ^ 2 - ‖pekarChosenField‖ ^ 2) := by
    rw [hn]
    ring
  rw [he, abs_mul]
  rw [show |(-2 : ℝ)| = 2 by norm_num]
  convert mul_le_mul_of_nonneg_left hrem (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> ring

/-- The vacuum Weyl exponent of the original field translation. -/
def pekarVacuumTranslationExponent (y : Spatial.EuclideanSpace3) : ℝ :=
  pekarTranslationDefect y / 2

theorem pekarVacuumTranslationExponent_nonneg (y : Spatial.EuclideanSpace3) :
    0 ≤ pekarVacuumTranslationExponent y :=
  div_nonneg (pekarTranslationDefect_nonneg _) (by norm_num)

theorem pekarVacuumTranslationExponent_global_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ y : Spatial.EuclideanSpace3,
      c * min (‖y‖ ^ 2) 1 ≤ pekarVacuumTranslationExponent y := by
  obtain ⟨c, hc, hbound⟩ := pekarTranslationDefect_global_lower
  refine ⟨c / 2, by positivity, ?_⟩
  intro y
  dsimp only [pekarVacuumTranslationExponent]
  linarith only [hbound y]

theorem pekarVacuumTranslationExponent_quartic_remainder (y : Spatial.EuclideanSpace3) :
    |pekarVacuumTranslationExponent y - pekarGaussianCoefficient * ‖y‖ ^ 2| ≤
      pekarTranslationPairingCubicConstant * ‖y‖ ^ 4 := by
  rw [pekarVacuumTranslationExponent, pekarGaussianCoefficient_eq_half_derivativeGram]
  have he : pekarTranslationDefect y / 2 - pekarFieldTranslationGramConstant / 2 * ‖y‖ ^ 2 =
      (pekarTranslationDefect y - pekarFieldTranslationGramConstant * ‖y‖ ^ 2) / 2 := by ring
  rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := pekarTranslationDefect_quartic_remainder y
  linarith only [h]

end Spatial
