import ExcitationUpperBound.Trial.ContractedFieldTaylor
import ExcitationUpperBound.Trial.ZeroPointGaussian

/-!
# The actual translation-vacuum scalar and its Gaussian energy

The coefficient comes from the genuine contracted Riesz field and the
orthogonal projection onto the three ordinary translation derivatives.
-/

noncomputable section

namespace Spatial

open Analysis MeasureTheory
open scoped InnerProductSpace BigOperators

theorem pekarFieldDirectionalDerivative_translation (y : Spatial.EuclideanSpace3) :
    pekarComplexTranslationProjection (pekarFieldDirectionalDerivative y) =
      pekarFieldDirectionalDerivative y := by
  rw [pekarComplexTranslationProjection_apply, pekarFieldDirectionalDerivative_internal, sub_zero]

theorem pekarFieldDirectionalDerivative_norm_sq (y : Spatial.EuclideanSpace3) :
    ‖pekarFieldDirectionalDerivative y‖^2 = pekarFieldTranslationGramConstant * ‖y‖^2 := by
  have he : hessianRealFieldInclusion (∑ j : Fin 3, y j • pekarFieldOrdinaryWordL2 [j]) =
      pekarFieldDirectionalDerivative y := by
    simp only [map_sum, map_smul, pekarFieldDirectionalDerivative, pekarDerivativeField]
  rw [← he, norm_hessianRealFieldInclusion]
  exact norm_sq_sum_smul_of_diagonal_gram _ _ pekarFieldDerivative_gram y

/-- Linear norm bound for the literal real relative field. -/
theorem pekarRealTranslationDifference_norm_le (y : Spatial.EuclideanSpace3) :
    ‖hessianRealFieldInclusion (pekarRealTranslationDifference y)‖ ≤
      pekarDerivativeNormSum 1 [] * ‖y‖ := by
  rw [pekarRealTranslationDifference_inclusion, norm_sub_rev]
  simpa only [pekarFieldWordSobolev_zero, pekarFieldWordSobolev_first,
    pekarFieldOrdinaryWordL2_nil_inclusion, pekarDerivativeNormSum, pekarDerivativeField]
    using lpTranslation_sobolev_norm_sub_le (pekarFieldWordSobolev []) y

/-- Literal scalar created by the translation part of the field operator. -/
def pekarTranslationVacuumEnergyScalar (y : Spatial.EuclideanSpace3) : ℂ :=
  ⟪pekarComplexTranslationProjection (pekarContractedField y),
    pekarComplexTranslationProjection (hessianRealFieldInclusion (pekarRealTranslationDifference y))⟫_ℂ

/-- Fixed finite cubic coefficient. -/
def pekarTranslationVacuumEnergyCubicConstant : ℝ :=
  pekarDerivativeNormSum 1 [] * (pekarContractedFieldTaylorConstant + pekarDerivativeNormSum 2 [] / 2)

theorem pekarTranslationVacuumEnergyCubicConstant_nonneg :
    0 ≤ pekarTranslationVacuumEnergyCubicConstant :=
  mul_nonneg (pekarDerivativeNormSum_nonneg _ _)
    (add_nonneg pekarContractedFieldTaylorConstant_nonneg
      (div_nonneg (pekarDerivativeNormSum_nonneg _ _) (by norm_num)))

/-- The actual scalar has quadratic term −λ|y|², with a global cubic
remainder. The statement retains the entire complex scalar. -/
theorem pekarTranslationVacuumEnergyScalar_cubic (y : Spatial.EuclideanSpace3) :
    ‖pekarTranslationVacuumEnergyScalar y +
      ((pekarGaussianCoefficient*‖y‖^2 : ℝ) : ℂ)‖ ≤
        pekarTranslationVacuumEnergyCubicConstant * ‖y‖^3 := by
  let d := pekarFieldDirectionalDerivative y
  let w := hessianRealFieldInclusion (pekarRealTranslationDifference y)
  let P := pekarComplexTranslationProjection
  have hPd : P d = d := pekarFieldDirectionalDerivative_translation y
  have he : pekarTranslationVacuumEnergyScalar y +
      ((pekarGaussianCoefficient*‖y‖^2 : ℝ) : ℂ) =
      ⟪P (pekarContractedField y+(1/2 : ℝ) • d),P w⟫_ℂ -
        (1/2 : ℝ) • ⟪d,P (w-d)⟫_ℂ := by
    simp only [map_add, P.map_smul_of_tower, map_sub, hPd, inner_add_left,
      inner_smul_left_eq_smul, inner_sub_right]
    change ⟪P (pekarContractedField y),P w⟫_ℂ +
      ((pekarGaussianCoefficient*‖y‖^2 : ℝ):ℂ) = _
    have hi : ⟪d,d⟫_ℂ = ((pekarFieldTranslationGramConstant * ‖y‖^2 : ℝ):ℂ) := by
      have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) d
      change ⟪d,d⟫_ℂ = (‖d‖ : ℂ)^2 at h
      rw [← Complex.ofReal_pow] at h
      rw [show ‖d‖^2 = pekarFieldTranslationGramConstant * ‖y‖^2 from
        pekarFieldDirectionalDerivative_norm_sq y] at h
      exact h
    rw [hi, pekarGaussianCoefficient_eq_half_derivativeGram]
    simp only [smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  have hl : ‖P (pekarContractedField y+(1/2 : ℝ) • d)‖ ≤
      pekarContractedFieldTaylorConstant*‖y‖^2 :=
    (pekarComplexTranslationProjection_norm_le _).trans (pekarContractedField_first_remainder y)
  have hw : ‖P w‖ ≤ pekarDerivativeNormSum 1 []*‖y‖ :=
    (pekarComplexTranslationProjection_norm_le _).trans (pekarRealTranslationDifference_norm_le y)
  have hd : ‖d‖ ≤ pekarDerivativeNormSum 1 []*‖y‖ := pekarFieldDirectionalDerivative_norm y
  have hr : ‖P (w-d)‖ ≤ ‖y‖^2*pekarDerivativeNormSum 2 [] := by
    apply (pekarComplexTranslationProjection_norm_le _).trans
    have h := pekarRealTranslationDifference_first_remainder y
    rw [← norm_hessianRealFieldInclusion] at h
    simpa only [map_sub, map_sum, map_smul, pekarDerivativeField,
      pekarFieldDirectionalDerivative, w, d] using h
  rw [he]
  calc
    _ ≤ ‖⟪P (pekarContractedField y+(1/2 : ℝ) • d),P w⟫_ℂ‖ +
        ‖(1/2 : ℝ) • ⟪d,P (w-d)⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ ‖P (pekarContractedField y+(1/2 : ℝ) • d)‖*‖P w‖ +
        (1/2 : ℝ)*(‖d‖*‖P (w-d)‖) := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      exact add_le_add (norm_inner_le_norm _ _)
        (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num))
    _ ≤ (pekarContractedFieldTaylorConstant*‖y‖^2)*(pekarDerivativeNormSum 1 []*‖y‖) +
        (1/2 : ℝ)*((pekarDerivativeNormSum 1 []*‖y‖)*(‖y‖^2*pekarDerivativeNormSum 2 [])) :=
      add_le_add (mul_le_mul hl hw (norm_nonneg _)
        (mul_nonneg pekarContractedFieldTaylorConstant_nonneg (sq_nonneg _)))
        (mul_le_mul_of_nonneg_left (mul_le_mul hd hr (norm_nonneg _)
          (mul_nonneg (pekarDerivativeNormSum_nonneg _ _) (norm_nonneg _))) (by norm_num))
    _ = _ := by unfold pekarTranslationVacuumEnergyCubicConstant; ring

theorem pekarContractedField_continuous : Continuous pekarContractedField := by
  have hψ : Continuous (fun y : Spatial.EuclideanSpace3 =>
      sobolevTranslation 1 (-y) pekarCenteredMinimizer) :=
    (continuous_sobolevTranslation_orbit 1 pekarCenteredMinimizer).comp continuous_neg
  have hφ : Continuous (fun y : Spatial.EuclideanSpace3 => lpTranslation 2 (-y) pekarChosenField) :=
    (continuous_lpTranslation_orbit 2 (by norm_num) pekarChosenField).comp continuous_neg
  have hH : Continuous (fun y => (pekarElectronAutocorrelation y).re) :=
    Complex.continuous_re.comp pekarElectronAutocorrelation_continuous
  have hD : Continuous (fun y : Spatial.EuclideanSpace3 => pekarDensityField
      (pekarCenteredMinimizer-sobolevTranslation 1 (-y) pekarCenteredMinimizer)) :=
    continuous_pekarDensityField.comp ((continuous_const : Continuous (fun _ : Spatial.EuclideanSpace3 =>
      pekarCenteredMinimizer)).sub hψ)
  have hA : Continuous (fun y : Spatial.EuclideanSpace3 =>
      ((pekarElectronAutocorrelation y).re-1) • pekarChosenField) :=
    (hH.sub continuous_const).smul continuous_const
  have hB : Continuous (fun y : Spatial.EuclideanSpace3 =>
      (1/2 : ℝ) • (lpTranslation 2 (-y) pekarChosenField-pekarChosenField)) :=
    (continuous_const : Continuous (fun _ : Spatial.EuclideanSpace3 => (1/2 : ℝ))).smul
      (hφ.sub (continuous_const : Continuous (fun _ : Spatial.EuclideanSpace3 => pekarChosenField)))
  have hE : Continuous (fun y : Spatial.EuclideanSpace3 =>
      ((pekarElectronAutocorrelation y).re-1) • pekarChosenField -
        (1/2 : ℝ) • (lpTranslation 2 (-y) pekarChosenField-pekarChosenField) +
        (1/2 : ℝ) • pekarDensityField
          (pekarCenteredMinimizer-sobolevTranslation 1 (-y) pekarCenteredMinimizer)) :=
    (hA.sub hB).add ((continuous_const : Continuous (fun _ : Spatial.EuclideanSpace3 => (1/2 : ℝ))).smul hD)
  exact hE.congr (fun y => (pekarContractedField_polarization y).symm)

theorem pekarTranslationVacuumEnergyScalar_continuous : Continuous pekarTranslationVacuumEnergyScalar := by
  have ht : Continuous (fun y : Spatial.EuclideanSpace3 => pekarChosenField-lpTranslation 2 y pekarChosenField) :=
    (continuous_const : Continuous (fun _ : Spatial.EuclideanSpace3 => pekarChosenField)).sub
      (continuous_lpTranslation_orbit 2 (by norm_num) pekarChosenField)
  have hw : Continuous (fun y => hessianRealFieldInclusion (pekarRealTranslationDifference y)) :=
    ht.congr (fun y => (pekarRealTranslationDifference_inclusion y).symm)
  exact (pekarComplexTranslationProjection.continuous.comp pekarContractedField_continuous).inner
    (pekarComplexTranslationProjection.continuous.comp hw)

/-- The integrated cubic error has the exact α⁻⁶ scale before division by
normalization. All measurability and integrability conditions are discharged. -/
theorem pekarTranslationVacuumEnergy_gaussian_error {α : ℝ} (hα : 0 < α) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2) •
        (pekarTranslationVacuumEnergyScalar y+((pekarGaussianCoefficient*‖y‖^2:ℝ):ℂ))) ∧
    ‖∫ y : Spatial.EuclideanSpace3, Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2) •
        (pekarTranslationVacuumEnergyScalar y+((pekarGaussianCoefficient*‖y‖^2:ℝ):ℂ))‖ ≤
      pekarTranslationVacuumEnergyCubicConstant*(α^6)⁻¹*
        gaussianMoment (V := Spatial.EuclideanSpace3) 3 pekarGaussianCoefficient := by
  have hc : Continuous (fun y : Spatial.EuclideanSpace3 =>
      Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2) •
        (pekarTranslationVacuumEnergyScalar y+((pekarGaussianCoefficient*‖y‖^2:ℝ):ℂ))) :=
    (by fun_prop : Continuous (fun y : Spatial.EuclideanSpace3 =>
      Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2))).smul
        (pekarTranslationVacuumEnergyScalar_continuous.add (by fun_prop))
  have h := gaussian_dominated_integrable_and_integral_bound _ hc.aestronglyMeasurable 3
    pekarGaussianCoefficient_pos hα (Filter.Eventually.of_forall (fun y => by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_left (pekarTranslationVacuumEnergyScalar_cubic y)
        (Real.exp_pos _).le).trans_eq (by ring)))
  simpa only [Spatial.EuclideanSpace3, finrank_euclideanSpace_fin, Nat.reduceAdd] using h

end Spatial
