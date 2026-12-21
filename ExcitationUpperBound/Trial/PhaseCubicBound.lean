import ExcitationUpperBound.Trial.Translation.RelativePhase
import ExcitationUpperBound.Trial.Translation.TranslationPairings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Cubic bound for the exact physical relative Weyl phase

The phase is the scalar product defined in `PekarRelativePhase`, not a
replacement remainder. Reality, translated integration by parts, and the
actual derivative Gram identity remove its constant, linear, and quadratic
terms. The resulting constant is independent of both momentum and coupling.
-/

noncomputable section

namespace Spatial

open Analysis Bosons MeasureTheory
open scoped InnerProductSpace BigOperators

theorem lpTranslation_real_smul (y : Spatial.EuclideanSpace3) (r : ℝ) (f : OnePhonon) :
    lpTranslation 2 y (r • f) = r • lpTranslation 2 y f :=
  (lpTranslation 2 y).toContinuousLinearMap.map_smul_of_tower r f

theorem pekarMomentumCorrection_complex_expansion (α : ℝ) (P : Spatial.EuclideanSpace3) :
    hessianRealFieldInclusion (pekarMomentumCorrection α P) =
      (α ^ 2 * landauPekarMass)⁻¹ •
        ∑ j : Fin 3, P j • pekarDerivativeField [j] := by
  simp only [pekarMomentumCorrection, map_smul, map_sum, pekarDerivativeField]

/-- The translated correction pairing is a finite sum of the concrete
ordinary derivative pairings. -/
theorem pekarMomentumCorrection_translation_pairing (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    (⟪pekarChosenField,
      lpTranslation 2 y (hessianRealFieldInclusion (pekarMomentumCorrection α P))⟫_ℂ).re =
      (α ^ 2 * landauPekarMass)⁻¹ *
        ∑ j : Fin 3, P j * pekarDerivativeTranslationPairing j y := by
  rw [pekarMomentumCorrection_complex_expansion, ← pekarDerivativeField_nil]
  simp only [lpTranslation_real_smul, map_sum, inner_smul_right_eq_smul, inner_sum]
  simp only [Complex.smul_re, Complex.re_sum, smul_eq_mul, pekarDerivativeTranslationPairing]

/-- Translated integration by parts for the complete momentum correction. -/
theorem pekarMomentumCorrection_translated_inner (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    ⟪hessianRealFieldInclusion (pekarMomentumCorrection α P),
      lpTranslation 2 y pekarChosenField⟫_ℂ =
      -⟪pekarChosenField,
        lpTranslation 2 y (hessianRealFieldInclusion (pekarMomentumCorrection α P))⟫_ℂ := by
  rw [pekarMomentumCorrection_complex_expansion, ← pekarDerivativeField_nil]
  simp only [lpTranslation_real_smul, map_sum, inner_smul_left_eq_smul,
    inner_smul_right_eq_smul, sum_inner, inner_sum, pekarDerivativeField_translated_inner,
    smul_neg, Finset.sum_neg_distrib, neg_neg]

/-- Sesquilinear expansion of the actual negative-imaginary dressing. -/
theorem momentumDressedPekarField_translation_inner_im
    (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    (⟪momentumDressedPekarField α P,
      lpTranslation 2 y (momentumDressedPekarField α P)⟫_ℂ).im =
      -2 * (⟪pekarChosenField,
        lpTranslation 2 y (hessianRealFieldInclusion (pekarMomentumCorrection α P))⟫_ℂ).re := by
  have hφ : (⟪pekarChosenField, lpTranslation 2 y pekarChosenField⟫_ℂ).im = 0 := by
    rw [← pekarFieldOrdinaryWordL2_nil_inclusion]
    exact realField_translation_inner_im y _ _
  have hη := realField_translation_inner_im y
    (pekarMomentumCorrection α P) (pekarMomentumCorrection α P)
  simp only [momentumDressedPekarField, map_sub, map_smul, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_I,
    pekarMomentumCorrection_translated_inner]
  simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, one_mul, neg_zero, hφ, hη]
  ring

/-- Exact real scalar formula for the defined relative Weyl phase. -/
theorem pekarRelativePhase_scalar_formula (α : ℝ) (hα : α ≠ 0) (P y : Spatial.EuclideanSpace3) :
    pekarRelativePhase α P y = -⟪P, y⟫_ℝ +
      (2 / landauPekarMass) *
        ∑ j : Fin 3, P j * pekarDerivativeTranslationPairing j y := by
  unfold pekarRelativePhase
  rw [oneBosonTranslation_apply, momentumDressedPekarField_translation_inner_im,
    pekarMomentumCorrection_translation_pairing]
  simp only [pekarDerivativeTranslationPairing_neg, mul_neg, Finset.sum_neg_distrib]
  have hM : landauPekarMass ≠ 0 := ne_of_gt landauPekarMass_pos
  field_simp

/-- Exact cancellation of the linear term, leaving only the cubic scalar
remainders of the actual derivative translation pairings. -/
theorem pekarRelativePhase_remainder_formula
    (α : ℝ) (hα : α ≠ 0) (P y : Spatial.EuclideanSpace3) :
    pekarRelativePhase α P y =
      (2 / landauPekarMass) * ∑ j : Fin 3, P j *
        (pekarDerivativeTranslationPairing j y - pekarFieldTranslationGramConstant * y j) := by
  rw [pekarRelativePhase_scalar_formula α hα P y]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hsum : (∑ j : Fin 3, P j * (pekarFieldTranslationGramConstant * y j)) =
      pekarFieldTranslationGramConstant * ⟪P, y⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  unfold landauPekarMass
  have hG : pekarFieldTranslationGramConstant ≠ 0 := ne_of_gt pekarFieldTranslationGramConstant_pos
  field_simp
  ring

/-- A concrete finite constant for the physical phase estimate. -/
def pekarPhaseCubicConstant : ℝ :=
  (2 / landauPekarMass) * ‖pekarChosenField‖ *
    ∑ j : Fin 3, pekarDerivativeNormSum 3 [j]

theorem pekarPhaseCubicConstant_nonneg : 0 ≤ pekarPhaseCubicConstant := by
  unfold pekarPhaseCubicConstant
  exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) landauPekarMass_pos.le) (norm_nonneg _))
    (Finset.sum_nonneg (fun j _ => pekarDerivativeNormSum_nonneg _ _))

/-- The exact relative Weyl phase is uniformly cubic in translation, with
the correct linear momentum dependence and no coupling-dependent constant. -/
theorem pekarRelativePhase_cubic_bound
    (α : ℝ) (hα : α ≠ 0) (P y : Spatial.EuclideanSpace3) :
    |pekarRelativePhase α P y| ≤ pekarPhaseCubicConstant * ‖P‖ * ‖y‖ ^ 3 := by
  rw [pekarRelativePhase_remainder_formula α hα P y, abs_mul,
    abs_of_pos (div_pos (by norm_num) landauPekarMass_pos)]
  have hcoeff : 0 ≤ 2 / landauPekarMass := by positivity [landauPekarMass_pos]
  calc
    _ ≤ (2 / landauPekarMass) * ∑ j : Fin 3,
        |P j * (pekarDerivativeTranslationPairing j y - pekarFieldTranslationGramConstant * y j)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hcoeff
    _ ≤ (2 / landauPekarMass) * ∑ j : Fin 3,
        ‖P‖ * (‖pekarChosenField‖ * (‖y‖ ^ 3 * pekarDerivativeNormSum 3 [j])) := by
      apply mul_le_mul_of_nonneg_left _ hcoeff
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (spatialCoordinate_abs_le_norm P j)
        (pekarDerivativeTranslationPairing_cubic_remainder j y) (abs_nonneg _) (norm_nonneg _)
    _ = pekarPhaseCubicConstant * ‖P‖ * ‖y‖ ^ 3 := by
      simp only [pekarPhaseCubicConstant, ← Finset.mul_sum]
      ring

end Spatial
