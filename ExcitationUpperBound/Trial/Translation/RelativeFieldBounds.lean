import ExcitationUpperBound.Trial.Translation.RelativePhase
import ExcitationUpperBound.Trial.SqueezedPekarGaussianExponent

/-!
# Bounds for the actual physical relative field

These estimates concern the unsqueezed displacement entering the exact
relative Weyl kernel. Their global lower bound is independent of momentum
and coupling because the real and imaginary field parts are orthogonal.
-/

noncomputable section

namespace Spatial

open Analysis Bosons MeasureTheory
open scoped InnerProductSpace BigOperators

theorem pekarMomentumTranslationDifference_inclusion (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    hessianRealFieldInclusion (pekarMomentumTranslationDifference α P y) =
      hessianRealFieldInclusion (pekarMomentumCorrection α P) -
        lpTranslation 2 y (hessianRealFieldInclusion (pekarMomentumCorrection α P)) := by
  rw [pekarMomentumTranslationDifference, map_sub, realFieldInclusion_translation]

/-- Exact real-imaginary decomposition of the physical relative field. -/
theorem pekarRelativeField_real_imaginary (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    pekarRelativeField α P y =
      hessianRealFieldInclusion (pekarRealTranslationDifference y) -
        Complex.I • hessianRealFieldInclusion (pekarMomentumTranslationDifference α P y) := by
  rw [pekarRelativeField, momentumDressedPekarField, oneBosonTranslation_apply,
    map_sub, map_smul, pekarRealTranslationDifference_inclusion,
    pekarMomentumTranslationDifference_inclusion, smul_sub]
  abel

/-- The imaginary momentum correction can only increase the relative
field's squared norm. -/
theorem pekarRelativeField_norm_sq (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    ‖pekarRelativeField α P y‖ ^ 2 = pekarTranslationDefect y +
      ‖pekarMomentumTranslationDifference α P y‖ ^ 2 := by
  rw [pekarRelativeField_real_imaginary, norm_sq_negative_imaginary_shift]
  · rw [norm_hessianRealFieldInclusion, norm_hessianRealFieldInclusion,
      pekarRealTranslationDifference_norm_sq]
  · rw [hessianRealFieldInclusion_inner]
    exact Complex.ofReal_im _

theorem pekarRelativeField_global_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ (α : ℝ) (P y : Spatial.EuclideanSpace3),
      c * min (‖y‖ ^ 2) 1 ≤ ‖pekarRelativeField α P y‖ ^ 2 := by
  obtain ⟨c, hc, hbound⟩ := pekarTranslationDefect_global_lower
  refine ⟨c, hc, ?_⟩
  intro α P y
  rw [pekarRelativeField_norm_sq]
  exact (hbound y).trans (le_add_of_nonneg_right (sq_nonneg _))

/-- The physical displacement differs from its linear translation mode
by an actual quadratic real remainder and a controlled imaginary shift. -/
theorem pekarRelativeField_first_remainder (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    ‖pekarRelativeField α P y - ∑ j : Fin 3, y j • pekarDerivativeField [j]‖ ≤
      ‖y‖ ^ 2 * pekarDerivativeNormSum 2 [] +
        (α ^ 2 * landauPekarMass)⁻¹ * ‖P‖ * pekarDerivativeNormSum 2 [] * ‖y‖ := by
  rw [pekarRelativeField_real_imaginary]
  have he : hessianRealFieldInclusion (pekarRealTranslationDifference y) -
      Complex.I • hessianRealFieldInclusion (pekarMomentumTranslationDifference α P y) -
        ∑ j : Fin 3, y j • pekarDerivativeField [j] =
      hessianRealFieldInclusion
        (pekarRealTranslationDifference y - ∑ j : Fin 3, y j • pekarFieldOrdinaryWordL2 [j]) -
          Complex.I • hessianRealFieldInclusion (pekarMomentumTranslationDifference α P y) := by
    simp only [map_sub, map_sum, map_smul, pekarDerivativeField]
    abel
  rw [he]
  calc
    _ ≤ ‖hessianRealFieldInclusion
        (pekarRealTranslationDifference y - ∑ j : Fin 3, y j • pekarFieldOrdinaryWordL2 [j])‖ +
          ‖Complex.I • hessianRealFieldInclusion (pekarMomentumTranslationDifference α P y)‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_hessianRealFieldInclusion, norm_smul, Complex.norm_I, one_mul, norm_hessianRealFieldInclusion]
      exact add_le_add (pekarRealTranslationDifference_first_remainder y)
        (pekarMomentumTranslationDifference_norm_le α P y)

end Spatial
