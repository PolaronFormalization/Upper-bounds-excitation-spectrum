import ExcitationUpperBound.Trial.ContractedFieldTaylor
import ExcitationUpperBound.Trial.PhaseCubicBound

/-! The actual contracted field has a quadratic translation commutator.
This follows directly from its proved first Taylor remainder and the
ordinary derivatives of the Pekar field. -/

noncomputable section

namespace Spatial

open Analysis
open scoped BigOperators

theorem pekarDerivativeField_translation_norm (w : List (Fin 3)) (y : Spatial.EuclideanSpace3) :
    ‖lpTranslation 2 y (pekarDerivativeField w)-pekarDerivativeField w‖ ≤
      pekarDerivativeNormSum 1 w*‖y‖ := by
  simpa only [pekarFieldWordSobolev_zero, pekarFieldWordSobolev_first,
    pekarDerivativeNormSum, pekarDerivativeField] using
    lpTranslation_sobolev_norm_sub_le (pekarFieldWordSobolev w) y

theorem pekarFieldDirectionalDerivative_translation_norm (y : Spatial.EuclideanSpace3) :
    ‖lpTranslation 2 y (pekarFieldDirectionalDerivative y)-pekarFieldDirectionalDerivative y‖ ≤
      pekarDerivativeNormSum 2 []*‖y‖^2 := by
  have he : lpTranslation 2 y (pekarFieldDirectionalDerivative y)-pekarFieldDirectionalDerivative y =
      ∑ j : Fin 3, y j • (lpTranslation 2 y (pekarDerivativeField [j])-pekarDerivativeField [j]) := by
    simp only [pekarFieldDirectionalDerivative, map_sum, lpTranslation_real_smul,
      smul_sub, Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ j : Fin 3, ‖y j • (lpTranslation 2 y (pekarDerivativeField [j])-pekarDerivativeField [j])‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, ‖y‖*(pekarDerivativeNormSum 1 [j]*‖y‖) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (spatialCoordinate_abs_le_norm y j)
        (pekarDerivativeField_translation_norm [j] y) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, pekarDerivativeNormSum]; ring

def pekarContractedFieldTranslationConstant : ℝ :=
  2*pekarContractedFieldTaylorConstant + (1/2 : ℝ)*pekarDerivativeNormSum 2 []

theorem pekarContractedFieldTranslationConstant_nonneg :
    0 ≤ pekarContractedFieldTranslationConstant :=
  add_nonneg (mul_nonneg (by norm_num) pekarContractedFieldTaylorConstant_nonneg)
    (mul_nonneg (by norm_num) (pekarDerivativeNormSum_nonneg _ _))

/-- Translating the literal contracted field changes it only quadratically.
This estimate holds for all translations, not just near the origin. -/
theorem pekarContractedField_translation_norm (y : Spatial.EuclideanSpace3) :
    ‖lpTranslation 2 y (pekarContractedField y)-pekarContractedField y‖ ≤
      pekarContractedFieldTranslationConstant*‖y‖^2 := by
  let e := pekarContractedField y + (1/2 : ℝ) • pekarFieldDirectionalDerivative y
  have he : lpTranslation 2 y (pekarContractedField y)-pekarContractedField y =
      (lpTranslation 2 y e-e) - (1/2 : ℝ) •
        (lpTranslation 2 y (pekarFieldDirectionalDerivative y)-pekarFieldDirectionalDerivative y) := by
    dsimp only [e]
    rw [map_add, lpTranslation_real_smul]
    module
  rw [he]
  calc
    _ ≤ (‖lpTranslation 2 y e‖+‖e‖) + (1/2 : ℝ)*
        ‖lpTranslation 2 y (pekarFieldDirectionalDerivative y)-pekarFieldDirectionalDerivative y‖ := by
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _)
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/2)]))
    _ ≤ (pekarContractedFieldTaylorConstant*‖y‖^2+pekarContractedFieldTaylorConstant*‖y‖^2) +
        (1/2 : ℝ)*(pekarDerivativeNormSum 2 []*‖y‖^2) := by
      rw [LinearIsometry.norm_map]
      exact add_le_add (add_le_add (pekarContractedField_first_remainder y)
        (pekarContractedField_first_remainder y))
        (mul_le_mul_of_nonneg_left (pekarFieldDirectionalDerivative_translation_norm y) (by norm_num))
    _ = _ := by unfold pekarContractedFieldTranslationConstant; ring

def pekarContractedFieldLocalConstant : ℝ :=
  pekarContractedFieldTaylorConstant+(1/2 : ℝ)*pekarDerivativeNormSum 1 []

theorem pekarContractedFieldLocalConstant_nonneg : 0 ≤ pekarContractedFieldLocalConstant :=
  add_nonneg pekarContractedFieldTaylorConstant_nonneg
    (mul_nonneg (by norm_num) (pekarDerivativeNormSum_nonneg _ _))

theorem pekarContractedField_norm (y : Spatial.EuclideanSpace3) :
    ‖pekarContractedField y‖ ≤ pekarContractedFieldTaylorConstant*‖y‖^2+
      (1/2 : ℝ)*pekarDerivativeNormSum 1 []*‖y‖ := by
  have h := norm_sub_le (pekarContractedField y+(1/2 : ℝ) • pekarFieldDirectionalDerivative y)
    ((1/2 : ℝ) • pekarFieldDirectionalDerivative y)
  rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)] at h
  apply h.trans
  exact add_le_add (pekarContractedField_first_remainder y)
    ((mul_le_mul_of_nonneg_left (pekarFieldDirectionalDerivative_norm y) (by norm_num)).trans_eq (by ring))

theorem pekarContractedField_local_norm (y : Spatial.EuclideanSpace3) (hy : ‖y‖ ≤ 1) :
    ‖pekarContractedField y‖ ≤ pekarContractedFieldLocalConstant*‖y‖ := by
  apply (pekarContractedField_norm y).trans
  have hs : ‖y‖^2 ≤ ‖y‖ := by nlinarith [norm_nonneg y]
  have h := mul_le_mul_of_nonneg_left hs pekarContractedFieldTaylorConstant_nonneg
  unfold pekarContractedFieldLocalConstant
  nlinarith

end Spatial
