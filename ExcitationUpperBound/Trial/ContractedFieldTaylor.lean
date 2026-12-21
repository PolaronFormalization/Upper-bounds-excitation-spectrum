import ExcitationUpperBound.Trial.Electron.ElectronTranslationQuadratic
import ExcitationUpperBound.Trial.Translation.TranslationProjection
import ExcitationUpperBound.Pekar.Density.DensityMapBounds

/-!
# Taylor estimate for the actual electron-contracted interaction field

The singular interaction is contracted through its established Riesz
cross-density map. Polarization expresses its first-order error entirely
in terms of genuine H¹ electron and L² field translations.
-/

noncomputable section

namespace Spatial

open Analysis MeasureTheory
open scoped InnerProductSpace BigOperators

/-- The actual Riesz field of ψ(x)ψ(x+y). -/
def pekarElectronCrossField (y : Spatial.EuclideanSpace3) : OnePhonon :=
  sobolevCrossDensityField pekarCenteredMinimizer
    (sobolevTranslation 1 (-y) pekarCenteredMinimizer)

/-- The real field coefficient remaining after the Pekar electron cancellation.
The physical interaction smearing carries the negative Riesz sign. -/
def pekarContractedField (y : Spatial.EuclideanSpace3) : OnePhonon :=
  (pekarElectronAutocorrelation y).re • pekarChosenField - pekarElectronCrossField y

/-- Polarization of the genuine density field, valid for arbitrary complex electrons. -/
theorem pekarDensityField_sub_polarization (u v : SobolevWeakSpace 1) :
    (2 : ℝ) • sobolevCrossDensityField u v =
      pekarDensityField u + pekarDensityField v - pekarDensityField (u-v) := by
  have h := pekarDensityField_real_variation (-1) u v
  norm_num only [mul_neg, mul_one, neg_one_smul, neg_one_sq, one_smul, sub_eq_add_neg] at h
  rw [← sub_eq_add_neg] at h
  rw [h]
  module

/-- Exact contracted-field identity; no singular pointwise L² kernel is introduced. -/
theorem pekarContractedField_polarization (y : Spatial.EuclideanSpace3) :
    pekarContractedField y =
      ((pekarElectronAutocorrelation y).re-1) • pekarChosenField -
        (1/2 : ℝ) • (lpTranslation 2 (-y) pekarChosenField-pekarChosenField) +
        (1/2 : ℝ) • pekarDensityField
          (pekarCenteredMinimizer-sobolevTranslation 1 (-y) pekarCenteredMinimizer) := by
  have h := pekarDensityField_sub_polarization pekarCenteredMinimizer
    (sobolevTranslation 1 (-y) pekarCenteredMinimizer)
  rw [pekarDensityField_translation] at h
  change (2:ℝ) • pekarElectronCrossField y = pekarChosenField +
    lpTranslation 2 (-y) pekarChosenField -
    pekarDensityField (pekarCenteredMinimizer-sobolevTranslation 1 (-y) pekarCenteredMinimizer) at h
  unfold pekarContractedField
  rw [show pekarElectronCrossField y = (1/2 : ℝ) • ((2:ℝ) • pekarElectronCrossField y) by module, h]
  module

/-- The first-order field coefficient is the ordinary positive derivative. -/
def pekarFieldDirectionalDerivative (y : Spatial.EuclideanSpace3) : OnePhonon :=
  ∑ j : Fin 3, y j • pekarDerivativeField [j]

theorem pekarFieldDirectionalDerivative_internal (y : Spatial.EuclideanSpace3) :
    pekarComplexInternalProjection (pekarFieldDirectionalDerivative y) = 0 := by
  have hj (j : Fin 3) : pekarComplexInternalProjection
      (hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j])) = 0 :=
    pekarComplexInternalProjection_derivative j
  simp only [pekarFieldDirectionalDerivative, map_sum,
    pekarComplexInternalProjection.map_smul_of_tower, pekarDerivativeField,
    hj, smul_zero, Finset.sum_const_zero]

theorem pekarFieldDirectionalDerivative_norm (y : Spatial.EuclideanSpace3) :
    ‖pekarFieldDirectionalDerivative y‖ ≤ pekarDerivativeNormSum 1 [] * ‖y‖ := by
  calc
    _ ≤ ∑ j : Fin 3, ‖y j • pekarDerivativeField [j]‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, ‖y‖ * ‖pekarDerivativeField [j]‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (spatialCoordinate_abs_le_norm y j) (norm_nonneg _)
    _ = _ := by simp only [← Finset.mul_sum, pekarDerivativeNormSum]; ring

/-- A fixed coefficient for the complete quadratic remainder. -/
def pekarContractedFieldTaylorConstant : ℝ :=
  (pekarElectronTranslationConstant^2/2)*‖pekarChosenField‖ +
    (1/2 : ℝ)*pekarDerivativeNormSum 2 [] +
    (1/2 : ℝ)*pekarDensityMapConstant*pekarElectronSobolevTranslationConstant^2

theorem pekarContractedFieldTaylorConstant_nonneg :
    0 ≤ pekarContractedFieldTaylorConstant := by
  unfold pekarContractedFieldTaylorConstant
  exact add_nonneg
    (add_nonneg (mul_nonneg (by positivity) (norm_nonneg _))
      (mul_nonneg (by norm_num) (pekarDerivativeNormSum_nonneg _ _)))
    (mul_nonneg (mul_nonneg (by norm_num) pekarDensityMapConstant_pos.le) (sq_nonneg _))

/-- Concrete first-order Taylor estimate for the actual contracted singular field. -/
theorem pekarContractedField_first_remainder (y : Spatial.EuclideanSpace3) :
    ‖pekarContractedField y + (1/2 : ℝ) • pekarFieldDirectionalDerivative y‖ ≤
      pekarContractedFieldTaylorConstant * ‖y‖^2 := by
  have hT : ‖lpTranslation 2 (-y) pekarChosenField - pekarChosenField -
      pekarFieldDirectionalDerivative y‖ ≤ ‖y‖^2*pekarDerivativeNormSum 2 [] := by
    have h := pekarTranslation_first_remainder [] (-y)
    simpa only [pekarDerivativeField_nil, PiLp.neg_apply, neg_smul,
      Finset.sum_neg_distrib, ← sub_eq_add_neg, norm_neg, pekarFieldDirectionalDerivative] using h
  have hψ : ‖pekarCenteredMinimizer-sobolevTranslation 1 (-y) pekarCenteredMinimizer‖ ≤
      pekarElectronSobolevTranslationConstant*‖y‖ := by
    simpa only [norm_sub_rev, norm_neg] using pekarElectronSobolevTranslation_norm_sub (-y)
  have hD : ‖pekarDensityField
      (pekarCenteredMinimizer-sobolevTranslation 1 (-y) pekarCenteredMinimizer)‖ ≤
      pekarDensityMapConstant*pekarElectronSobolevTranslationConstant^2*‖y‖^2 := by
    apply (pekarDensityField_norm_le_quadratic _).trans
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hψ 2)
      pekarDensityMapConstant_pos.le
    convert! hs using 1 <;> ring
  rw [pekarContractedField_polarization]
  have he :
      ((pekarElectronAutocorrelation y).re-1) • pekarChosenField -
        (1/2 : ℝ) • (lpTranslation 2 (-y) pekarChosenField-pekarChosenField) +
        (1/2 : ℝ) • pekarDensityField
          (pekarCenteredMinimizer-sobolevTranslation 1 (-y) pekarCenteredMinimizer) +
        (1/2 : ℝ) • pekarFieldDirectionalDerivative y =
      ((pekarElectronAutocorrelation y).re-1) • pekarChosenField -
        (1/2 : ℝ) • (lpTranslation 2 (-y) pekarChosenField-pekarChosenField-
          pekarFieldDirectionalDerivative y) +
        (1/2 : ℝ) • pekarDensityField
          (pekarCenteredMinimizer-sobolevTranslation 1 (-y) pekarCenteredMinimizer) := by module
  rw [he]
  calc
    _ ≤ ‖((pekarElectronAutocorrelation y).re-1) • pekarChosenField‖ +
        ‖(1/2 : ℝ) • (lpTranslation 2 (-y) pekarChosenField-pekarChosenField-
          pekarFieldDirectionalDerivative y)‖ +
        ‖(1/2 : ℝ) • pekarDensityField
          (pekarCenteredMinimizer-sobolevTranslation 1 (-y) pekarCenteredMinimizer)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ((pekarElectronTranslationConstant^2/2)*‖y‖^2)*‖pekarChosenField‖ +
        (1/2 : ℝ)*(‖y‖^2*pekarDerivativeNormSum 2 []) +
        (1/2 : ℝ)*(pekarDensityMapConstant*pekarElectronSobolevTranslationConstant^2*‖y‖^2) := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (pekarElectronAutocorrelation_re_sub_one y) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hT (by norm_num)))
        (mul_le_mul_of_nonneg_left hD (by norm_num))
    _ = _ := by unfold pekarContractedFieldTaylorConstant; ring

/-- The whole internal contracted field begins at quadratic order. -/
theorem pekarContractedField_internal_norm (y : Spatial.EuclideanSpace3) :
    ‖pekarComplexInternalProjection (pekarContractedField y)‖ ≤
      pekarContractedFieldTaylorConstant*‖y‖^2 := by
  have hi : pekarComplexInternalProjection
      (pekarContractedField y + (1/2 : ℝ) • pekarFieldDirectionalDerivative y) =
      pekarComplexInternalProjection (pekarContractedField y) := by
    rw [map_add, pekarComplexInternalProjection.map_smul_of_tower,
      pekarFieldDirectionalDerivative_internal, smul_zero, add_zero]
  rw [← hi]
  apply (pekarComplexInternalProjection.le_opNorm _).trans
  calc
    _ ≤ 1 * ‖pekarContractedField y + (1/2 : ℝ) • pekarFieldDirectionalDerivative y‖ :=
      mul_le_mul_of_nonneg_right pekarComplexInternalProjection_norm_le (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact pekarContractedField_first_remainder y

end Spatial
