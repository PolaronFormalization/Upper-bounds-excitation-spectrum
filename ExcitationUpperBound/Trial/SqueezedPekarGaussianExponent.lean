import ExcitationUpperBound.Trial.Gaussian.GaussianExponent
import ExcitationUpperBound.Analysis.SymmetricContractionRemainder
import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingTransform

/-!
# Gaussian exponent for the actual finite squeezing transforms

Real and imaginary field components are transformed on actual real L².
The chosen modes must be orthogonal to the three ordinary translation
derivatives. All estimates are uniform in the number and choice of modes.
-/

noncomputable section

namespace Spatial

open Analysis Bosons MeasureTheory
open scoped BigOperators InnerProductSpace

abbrev RealOnePhonon := Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

/-- The real field difference before complexification. -/
def pekarRealTranslationDifference (y : Spatial.EuclideanSpace3) : RealOnePhonon :=
  pekarFieldOrdinaryWordL2 [] - realFieldTranslation y (pekarFieldOrdinaryWordL2 [])

theorem pekarRealTranslationDifference_inclusion (y : Spatial.EuclideanSpace3) :
    hessianRealFieldInclusion (pekarRealTranslationDifference y) =
      pekarChosenField - lpTranslation 2 y pekarChosenField := by
  rw [pekarRealTranslationDifference, map_sub, realFieldInclusion_translation,
    pekarFieldOrdinaryWordL2_nil_inclusion]

theorem pekarRealTranslationDifference_norm_sq (y : Spatial.EuclideanSpace3) :
    ‖pekarRealTranslationDifference y‖ ^ 2 = pekarTranslationDefect y := by
  rw [← norm_hessianRealFieldInclusion, pekarRealTranslationDifference_inclusion]
  rfl

theorem pekarRealTranslationDifference_first_remainder (y : Spatial.EuclideanSpace3) :
    ‖pekarRealTranslationDifference y - ∑ j : Fin 3, y j • pekarFieldOrdinaryWordL2 [j]‖ ≤
      ‖y‖ ^ 2 * pekarDerivativeNormSum 2 [] := by
  rw [← norm_hessianRealFieldInclusion]
  simp only [map_sub, map_sum, map_smul, pekarRealTranslationDifference_inclusion]
  have h := pekarTranslation_first_remainder [] y
  simp only [pekarDerivativeField_nil] at h
  have he : pekarChosenField - lpTranslation 2 y pekarChosenField -
      (∑ j : Fin 3, y j • hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j])) =
      -(lpTranslation 2 y pekarChosenField - pekarChosenField +
        ∑ j : Fin 3, y j • pekarDerivativeField [j]) := by
    unfold pekarDerivativeField
    abel
  rw [he, norm_neg]
  exact h

variable {K : Type*} {M : ℕ}

/-- Quartic error constant, uniform over all finite squeezing contractions
which fix the translation derivatives. -/
def pekarSqueezedQuarticConstant : ℝ :=
  pekarTranslationPairingCubicConstant + (pekarDerivativeNormSum 2 []) ^ 2 / 2

theorem pekarSqueezedQuarticConstant_nonneg : 0 ≤ pekarSqueezedQuarticConstant := by
  exact add_nonneg pekarTranslationPairingCubicConstant_nonneg
    (div_nonneg (sq_nonneg _) (by norm_num))

/-- The real part of the actual squeezed exponent has the same leading
Gaussian coefficient. Symmetry and fixing the linear translation modes
make the squeezing error quadratic in the first Taylor remainder. -/
theorem finiteSqueezed_real_translation_quartic
    (b : HilbertBasis (Fin M ⊕ K) ℝ RealOnePhonon) (d : Fin M → ℝ)
    (hd : ∀ i, 0 ≤ d i)
    (horth : ∀ i : Fin M, ∀ j : Fin 3, ⟪b (Sum.inl i), pekarFieldOrdinaryWordL2 [j]⟫_ℝ = 0)
    (y : Spatial.EuclideanSpace3) :
    |‖finiteSqueezingPositionTransform b d (pekarRealTranslationDifference y)‖ ^ 2 / 2 -
      pekarGaussianCoefficient * ‖y‖ ^ 2| ≤ pekarSqueezedQuarticConstant * ‖y‖ ^ 4 := by
  let v : RealOnePhonon := ∑ j : Fin 3, y j • pekarFieldOrdinaryWordL2 [j]
  have hv : finiteSqueezingPositionTransform b d v = v := by
    dsimp only [v]
    simp only [map_sum, map_smul,
      finiteSqueezingPositionTransform_eq_self_of_orthogonal b d _ (fun i => horth i _)]
  have hs := symmetric_contraction_fixed_vector_norm_sq_difference
    (finiteSqueezingPositionTransform b d) (finiteSqueezingPositionTransform_isSymmetric b d)
    (finiteSqueezingPositionTransform_norm_le b d hd) v (pekarRealTranslationDifference y) hv
  have hr := pekarRealTranslationDifference_first_remainder y
  have hrsq := mul_self_le_mul_self (norm_nonneg _) hr
  rw [pekarRealTranslationDifference_norm_sq] at hs
  have hφ := pekarTranslationDefect_quartic_remainder y
  have ht := abs_sub_le
    (‖finiteSqueezingPositionTransform b d (pekarRealTranslationDifference y)‖ ^ 2)
    (pekarTranslationDefect y) (pekarFieldTranslationGramConstant * ‖y‖ ^ 2)
  have he : ‖finiteSqueezingPositionTransform b d (pekarRealTranslationDifference y)‖ ^ 2 / 2 -
      pekarGaussianCoefficient * ‖y‖ ^ 2 =
      (‖finiteSqueezingPositionTransform b d (pekarRealTranslationDifference y)‖ ^ 2 -
        pekarFieldTranslationGramConstant * ‖y‖ ^ 2) / 2 := by
    rw [pekarGaussianCoefficient_eq_half_derivativeGram]
    ring
  rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  change ‖pekarRealTranslationDifference y - v‖ * ‖pekarRealTranslationDifference y - v‖ ≤ _ at hrsq
  dsimp only [pekarSqueezedQuarticConstant]
  nlinarith only [hs, hrsq, hφ, ht]

/-- The real translation defect of the imaginary momentum correction. -/
def pekarMomentumTranslationDifference (α : ℝ) (P y : Spatial.EuclideanSpace3) : RealOnePhonon :=
  pekarMomentumCorrection α P - realFieldTranslation y (pekarMomentumCorrection α P)

theorem pekarRealWordTranslation_lipschitz (w : List (Fin 3)) (y : Spatial.EuclideanSpace3) :
    ‖pekarFieldOrdinaryWordL2 w - realFieldTranslation y (pekarFieldOrdinaryWordL2 w)‖ ≤
      pekarDerivativeNormSum 1 w * ‖y‖ := by
  have h := lpTranslation_sobolev_norm_sub_le (pekarFieldWordSobolev w) y
  simp only [pekarFieldWordSobolev_zero, pekarFieldWordSobolev_first,
    norm_hessianRealFieldInclusion] at h
  rw [← norm_hessianRealFieldInclusion, map_sub, realFieldInclusion_translation, norm_sub_rev]
  simpa only [pekarDerivativeNormSum, pekarDerivativeField_norm] using h

/-- Uniform translation estimate for the actual imaginary momentum shift,
before imposing the physical momentum range. -/
theorem pekarMomentumTranslationDifference_norm_le (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    ‖pekarMomentumTranslationDifference α P y‖ ≤
      (α ^ 2 * landauPekarMass)⁻¹ * ‖P‖ * pekarDerivativeNormSum 2 [] * ‖y‖ := by
  let r := (α ^ 2 * landauPekarMass)⁻¹
  have hr : 0 ≤ r := inv_nonneg.mpr (mul_nonneg (sq_nonneg _) landauPekarMass_pos.le)
  have he : pekarMomentumTranslationDifference α P y = r • ∑ j : Fin 3,
      P j • (pekarFieldOrdinaryWordL2 [j] - realFieldTranslation y (pekarFieldOrdinaryWordL2 [j])) := by
    simp only [pekarMomentumTranslationDifference, pekarMomentumCorrection, r,
      map_smul, map_sum, smul_sub, Finset.sum_sub_distrib]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  calc
    _ ≤ r * ∑ j : Fin 3, ‖P j •
        (pekarFieldOrdinaryWordL2 [j] - realFieldTranslation y (pekarFieldOrdinaryWordL2 [j]))‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hr
    _ ≤ r * ∑ j : Fin 3, ‖P‖ * (pekarDerivativeNormSum 1 [j] * ‖y‖) := by
      apply mul_le_mul_of_nonneg_left _ hr
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (spatialCoordinate_abs_le_norm P j)
        (pekarRealWordTranslation_lipschitz [j] y) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      change r * (‖P‖ * (pekarDerivativeNormSum 2 [] * ‖y‖)) =
        r * ‖P‖ * pekarDerivativeNormSum 2 [] * ‖y‖
      ring

/-- A uniform coefficient for the squeezed imaginary translation norm. -/
def pekarSqueezedMomentumNormConstant (β : ℝ) : ℝ :=
  (Real.sqrt (Real.sqrt β))⁻¹ * Real.sqrt (2 * landauPekarMass) *
    pekarDerivativeNormSum 2 [] / landauPekarMass

theorem pekarSqueezedMomentumNormConstant_nonneg (β : ℝ) :
    0 ≤ pekarSqueezedMomentumNormConstant β := by
  exact div_nonneg (mul_nonneg
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    (pekarDerivativeNormSum_nonneg _ _)) landauPekarMass_pos.le

theorem finiteSqueezed_momentum_translation_norm_le
    (b : HilbertBasis (Fin M ⊕ K) ℝ RealOnePhonon) (d : Fin M → ℝ)
    {β α : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hgap : ∀ i, β ≤ 1 - d i)
    (hα : 0 < α) (P y : Spatial.EuclideanSpace3)
    (hP : ‖P‖ ≤ Real.sqrt (2 * landauPekarMass) * α) :
    ‖finiteSqueezingMomentumTransform b d (pekarMomentumTranslationDifference α P y)‖ ≤
      (pekarSqueezedMomentumNormConstant β / α) * ‖y‖ := by
  have hT := finiteSqueezingMomentumTransform_norm_le b d hβ hβ1 hgap
  have hδ := pekarMomentumTranslationDifference_norm_le α P y
  have hr : 0 ≤ (α ^ 2 * landauPekarMass)⁻¹ := by positivity [landauPekarMass_pos]
  have hroot : 0 ≤ (Real.sqrt (Real.sqrt β))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc
    _ ≤ ‖finiteSqueezingMomentumTransform b d‖ * ‖pekarMomentumTranslationDifference α P y‖ :=
      (finiteSqueezingMomentumTransform b d).le_opNorm _
    _ ≤ (Real.sqrt (Real.sqrt β))⁻¹ *
        ((α ^ 2 * landauPekarMass)⁻¹ * ‖P‖ * pekarDerivativeNormSum 2 [] * ‖y‖) :=
      mul_le_mul hT hδ (norm_nonneg _) hroot
    _ ≤ (Real.sqrt (Real.sqrt β))⁻¹ *
        ((α ^ 2 * landauPekarMass)⁻¹ *
          (Real.sqrt (2 * landauPekarMass) * α) * pekarDerivativeNormSum 2 [] * ‖y‖) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hr)
            (pekarDerivativeNormSum_nonneg _ _)) (norm_nonneg _)) hroot
    _ = _ := by
      dsimp only [pekarSqueezedMomentumNormConstant]
      have hM : landauPekarMass ≠ 0 := ne_of_gt landauPekarMass_pos
      field_simp
      <;> ring

/-- The actual finite-squeezed relative field, with the corrected negative
imaginary momentum dressing. -/
def finiteSqueezedPekarRelativeField
    (b : HilbertBasis (Fin M ⊕ K) ℝ RealOnePhonon) (d : Fin M → ℝ)
    (α : ℝ) (P y : Spatial.EuclideanSpace3) : OnePhonon :=
  hessianRealFieldInclusion (finiteSqueezingPositionTransform b d (pekarRealTranslationDifference y)) -
    Complex.I • hessianRealFieldInclusion
      (finiteSqueezingMomentumTransform b d (pekarMomentumTranslationDifference α P y))

/-- The squared norm is the sum of the real and imaginary squares. -/
theorem finiteSqueezedPekarRelativeField_norm_sq
    (b : HilbertBasis (Fin M ⊕ K) ℝ RealOnePhonon) (d : Fin M → ℝ)
    (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    ‖finiteSqueezedPekarRelativeField b d α P y‖ ^ 2 =
      ‖finiteSqueezingPositionTransform b d (pekarRealTranslationDifference y)‖ ^ 2 +
      ‖finiteSqueezingMomentumTransform b d (pekarMomentumTranslationDifference α P y)‖ ^ 2 := by
  rw [finiteSqueezedPekarRelativeField, norm_sq_negative_imaginary_shift]
  · rw [norm_hessianRealFieldInclusion, norm_hessianRealFieldInclusion]
  · rw [hessianRealFieldInclusion_inner]
    exact Complex.ofReal_im _

def finiteSqueezedPekarTranslationExponent
    (b : HilbertBasis (Fin M ⊕ K) ℝ RealOnePhonon) (d : Fin M → ℝ)
    (α : ℝ) (P y : Spatial.EuclideanSpace3) : ℝ :=
  ‖finiteSqueezedPekarRelativeField b d α P y‖ ^ 2 / 2

/-- Global coercivity of the actual squeezed exponent, uniform over all
finite mode choices with the same positive Hessian gap. -/
theorem finiteSqueezedPekarTranslationExponent_global_lower
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (b : HilbertBasis (Fin M ⊕ K) ℝ RealOnePhonon)
      (d : Fin M → ℝ), (∀ i, β ≤ 1 - d i) → ∀ α P y,
      c * min (‖y‖ ^ 2) 1 ≤ finiteSqueezedPekarTranslationExponent b d α P y := by
  obtain ⟨c, hc, hfield⟩ := pekarTranslationDefect_global_lower
  let r := Real.sqrt (Real.sqrt β)
  have hr : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hβ)
  refine ⟨r ^ 2 * c / 2, by positivity, ?_⟩
  intro b d hgap α P y
  have hd (i : Fin M) : d i < 1 := by linarith only [hgap i, hβ]
  have h := finiteSqueezingPositionTransform_lower_bound b d hd hβ hβ1 hgap
    (pekarRealTranslationDifference y)
  have hs := mul_self_le_mul_self (mul_nonneg hr.le (norm_nonneg _)) h
  have hnorm := pekarRealTranslationDifference_norm_sq y
  have hl := mul_le_mul_of_nonneg_left (hfield y) (sq_nonneg r)
  rw [finiteSqueezedPekarTranslationExponent, finiteSqueezedPekarRelativeField_norm_sq]
  nlinarith only [hs, hnorm, hl,
    sq_nonneg ‖finiteSqueezingMomentumTransform b d (pekarMomentumTranslationDifference α P y)‖]

/-- The full concrete exponent has the required small quadratic plus
quartic error. Its constants are independent of the finite mode space,
the cutoff, momentum, and coupling. -/
theorem finiteSqueezedPekarTranslationExponent_remainder
    (b : HilbertBasis (Fin M ⊕ K) ℝ RealOnePhonon) (d : Fin M → ℝ)
    (hd : ∀ i, 0 ≤ d i)
    (horth : ∀ i : Fin M, ∀ j : Fin 3, ⟪b (Sum.inl i), pekarFieldOrdinaryWordL2 [j]⟫_ℝ = 0)
    {β α : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hgap : ∀ i, β ≤ 1 - d i)
    (hα : 0 < α) (P y : Spatial.EuclideanSpace3)
    (hP : ‖P‖ ≤ Real.sqrt (2 * landauPekarMass) * α) :
    |finiteSqueezedPekarTranslationExponent b d α P y - pekarGaussianCoefficient * ‖y‖ ^ 2| ≤
      (pekarSqueezedMomentumNormConstant β ^ 2 / (2 * α ^ 2)) * ‖y‖ ^ 2 +
        pekarSqueezedQuarticConstant * ‖y‖ ^ 4 := by
  have hr := finiteSqueezed_real_translation_quartic b d hd horth y
  have hi := finiteSqueezed_momentum_translation_norm_le b d hβ hβ1 hgap hα P y hP
  have hisq := mul_self_le_mul_self (norm_nonneg _) hi
  have he : (pekarSqueezedMomentumNormConstant β / α * ‖y‖) *
      (pekarSqueezedMomentumNormConstant β / α * ‖y‖) / 2 =
      pekarSqueezedMomentumNormConstant β ^ 2 / (2 * α ^ 2) * ‖y‖ ^ 2 := by ring
  have hib : ‖finiteSqueezingMomentumTransform b d (pekarMomentumTranslationDifference α P y)‖ ^ 2 / 2 ≤
      pekarSqueezedMomentumNormConstant β ^ 2 / (2 * α ^ 2) * ‖y‖ ^ 2 := by
    rw [← he]
    nlinarith only [hisq]
  rw [finiteSqueezedPekarTranslationExponent, finiteSqueezedPekarRelativeField_norm_sq]
  have hsplit :
      (‖finiteSqueezingPositionTransform b d (pekarRealTranslationDifference y)‖ ^ 2 +
        ‖finiteSqueezingMomentumTransform b d (pekarMomentumTranslationDifference α P y)‖ ^ 2) / 2 -
          pekarGaussianCoefficient * ‖y‖ ^ 2 =
      (‖finiteSqueezingPositionTransform b d (pekarRealTranslationDifference y)‖ ^ 2 / 2 -
        pekarGaussianCoefficient * ‖y‖ ^ 2) +
          ‖finiteSqueezingMomentumTransform b d (pekarMomentumTranslationDifference α P y)‖ ^ 2 / 2 := by ring
  rw [hsplit]
  have habs := abs_add_le
    (‖finiteSqueezingPositionTransform b d (pekarRealTranslationDifference y)‖ ^ 2 / 2 -
      pekarGaussianCoefficient * ‖y‖ ^ 2)
    (‖finiteSqueezingMomentumTransform b d (pekarMomentumTranslationDifference α P y)‖ ^ 2 / 2)
  have himnon : 0 ≤
      ‖finiteSqueezingMomentumTransform b d (pekarMomentumTranslationDifference α P y)‖ ^ 2 / 2 := by positivity
  rw [abs_of_nonneg himnon] at habs
  linarith only [habs, hr, hib]

end Spatial
