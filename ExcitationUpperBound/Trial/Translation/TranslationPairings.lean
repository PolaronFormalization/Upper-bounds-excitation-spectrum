import ExcitationUpperBound.Trial.Translation.TranslationDerivatives
import ExcitationUpperBound.Analysis.Sobolev.SobolevTranslations
import Mathlib.Tactic.LinearCombination

/-!
# Real translated Pekar pairings and their cubic remainder

All scalar coefficients in this file come from pairings of the actual
represented real field and its ordinary derivatives. Translation preserves
that real subspace, and integration by parts is applied on the actual
Sobolev graph, including after translation.
-/

noncomputable section

namespace Spatial

open Analysis MeasureTheory
open scoped BigOperators InnerProductSpace

/-- Translation on real L², with the same `x-y` convention as the physical
complex one-phonon translation. -/
def realFieldTranslation (y : Spatial.EuclideanSpace3) :
    Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3) :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x => x - y) (measurePreserving_sub_right volume y)

/-- The canonical real inclusion intertwines the actual translations. -/
theorem realFieldInclusion_translation (y : Spatial.EuclideanSpace3)
    (f : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :
    hessianRealFieldInclusion (realFieldTranslation y f) =
      lpTranslation 2 y (hessianRealFieldInclusion f) := by
  apply Lp.ext
  have hreal := Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume y)
  have hpull := (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) y).quasiMeasurePreserving.ae
    (hessianRealFieldInclusion_ae f)
  filter_upwards [hessianRealFieldInclusion_ae (realFieldTranslation y f),
    lpTranslation_ae 2 y (hessianRealFieldInclusion f), hreal, hpull] with x hi ht hr hp
  exact hi.trans ((congrArg Complex.ofReal hr).trans (hp.symm.trans ht.symm))

/-- Every translated pairing of real fields is real. -/
theorem realField_translation_inner_im (y : Spatial.EuclideanSpace3)
    (f g : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :
    (⟪hessianRealFieldInclusion f,
      lpTranslation 2 y (hessianRealFieldInclusion g)⟫_ℂ).im = 0 := by
  rw [← realFieldInclusion_translation, hessianRealFieldInclusion_inner]
  exact Complex.ofReal_im _

/-- Smooth mixed ordinary derivatives commute as represented L² classes. -/
theorem pekarFieldOrdinaryWordL2_perm {w z : List (Fin 3)} (h : w.Perm z) :
    pekarFieldOrdinaryWordL2 w = pekarFieldOrdinaryWordL2 z := by
  apply Lp.ext
  have he := coordinateWordDerivative_perm (m := w.length) h
    (pekarFieldConvolutionRepresentative_contDiff.of_le (by simp)) (le_refl w.length)
  filter_upwards [pekarFieldOrdinaryWordL2_ae w, pekarFieldOrdinaryWordL2_ae z] with x hw hz
  exact hw.trans ((congrFun he x).trans hz.symm)

theorem pekarDerivativeField_inner_first (j : Fin 3) :
    ⟪pekarDerivativeField [], pekarDerivativeField [j]⟫_ℂ = 0 := by
  rw [pekarDerivativeField, pekarDerivativeField, hessianRealFieldInclusion_inner,
    pekarFieldOrdinaryWord_self_derivative_inner_eq_zero [] j, Complex.ofReal_zero]

theorem pekarDerivativeField_inner_second (j k : Fin 3) :
    ⟪pekarDerivativeField [], pekarDerivativeField [j, k]⟫_ℂ =
      (-(if j = k then pekarFieldTranslationGramConstant else 0) : ℝ) := by
  rw [pekarDerivativeField, pekarDerivativeField, hessianRealFieldInclusion_inner,
    pekarFieldOrdinaryWord_inner_derivative [] [k] j, pekarFieldDerivative_gram]

/-- Odd third derivatives have zero pairing with the field. This follows
from integration by parts and commuting ordinary derivatives; no separate
pointwise parity theorem is required. -/
theorem pekarDerivativeField_inner_third (i j k : Fin 3) :
    ⟪pekarDerivativeField [], pekarDerivativeField [i, j, k]⟫_ℂ = 0 := by
  have h₀ := pekarFieldOrdinaryWord_inner_derivative [] [j, k] i
  have h₁ := pekarFieldOrdinaryWord_inner_derivative [i] [k] j
  have h₂ := pekarFieldOrdinaryWord_inner_derivative [j, i] [] k
  have hp : pekarFieldOrdinaryWordL2 [k, j, i] = pekarFieldOrdinaryWordL2 [i, j, k] := by
    simpa using pekarFieldOrdinaryWordL2_perm (List.reverse_perm [i, j, k])
  rw [hp, real_inner_comm (pekarFieldOrdinaryWordL2 [])
    (pekarFieldOrdinaryWordL2 [i, j, k])] at h₂
  have hz : ⟪pekarFieldOrdinaryWordL2 [], pekarFieldOrdinaryWordL2 [i, j, k]⟫_ℝ = 0 := by
    linarith only [h₀, h₁, h₂]
  rw [pekarDerivativeField, pekarDerivativeField, hessianRealFieldInclusion_inner,
    hz, Complex.ofReal_zero]

/-- Integration by parts remains valid when the derivative on the right
has been translated. -/
theorem pekarDerivativeField_translated_inner (j : Fin 3) (y : Spatial.EuclideanSpace3) :
    ⟪pekarDerivativeField [], lpTranslation 2 y (pekarDerivativeField [j])⟫_ℂ =
      -⟪pekarDerivativeField [j], lpTranslation 2 y (pekarDerivativeField [])⟫_ℂ := by
  simpa only [pekarDerivativeField, sobolevTranslation_coordinate, pekarFieldWordSobolev_zero,
    pekarFieldWordSobolev_first] using
      sobolev_derivative_inner (pekarFieldWordSobolev [])
        (sobolevTranslation 1 y (pekarFieldWordSobolev [])) j

/-- The exact scalar pairing which supplies the momentum-dependent phase. -/
def pekarDerivativeTranslationPairing (j : Fin 3) (y : Spatial.EuclideanSpace3) : ℝ :=
  (⟪pekarDerivativeField [], lpTranslation 2 y (pekarDerivativeField [j])⟫_ℂ).re

theorem pekarDerivativeTranslationPairing_neg (j : Fin 3) (y : Spatial.EuclideanSpace3) :
    pekarDerivativeTranslationPairing j (-y) = -pekarDerivativeTranslationPairing j y := by
  unfold pekarDerivativeTranslationPairing
  rw [lpTranslation_two_inner, neg_neg]
  have hcomm := @inner_re_symm ℂ OnePhonon _ _ _
    (lpTranslation 2 y (pekarDerivativeField [])) (pekarDerivativeField [j])
  change (⟪lpTranslation 2 y (pekarDerivativeField []), pekarDerivativeField [j]⟫_ℂ).re =
    (⟪pekarDerivativeField [j], lpTranslation 2 y (pekarDerivativeField [])⟫_ℂ).re at hcomm
  rw [hcomm, pekarDerivativeField_translated_inner j y, Complex.neg_re, neg_neg]

/-- The scalar translation pairing has its precise linear coefficient and
a concrete cubic remainder. All constants are norms of already constructed
ordinary Pekar derivatives. -/
theorem pekarDerivativeTranslationPairing_cubic_remainder
    (j : Fin 3) (y : Spatial.EuclideanSpace3) :
    |pekarDerivativeTranslationPairing j y - pekarFieldTranslationGramConstant * y j| ≤
      ‖pekarChosenField‖ * (‖y‖ ^ 3 * pekarDerivativeNormSum 3 [j]) := by
  let R := pekarTranslationLineDerivative y 0 [j] 1 -
    pekarTranslationLineDerivative y 0 [j] 0 -
    pekarTranslationLineDerivative y 1 [j] 0 -
    (1 / 2 : ℝ) • pekarTranslationLineDerivative y 2 [j] 0
  have hR := pekarTranslation_second_remainder [j] y
  have hpair : (⟪pekarDerivativeField [], R⟫_ℂ).re =
      pekarDerivativeTranslationPairing j y - pekarFieldTranslationGramConstant * y j := by
    simp only [R, pekarTranslationLineDerivative, one_smul, zero_smul, lpTranslation_zero,
      inner_sub_right, inner_neg_right, inner_smul_right_eq_smul, inner_sum,
      pekarDerivativeField_inner_first, pekarDerivativeField_inner_second,
      pekarDerivativeField_inner_third, smul_zero, Finset.sum_const_zero, neg_zero,
      sub_zero, pekarDerivativeTranslationPairing, Complex.sub_re, Complex.neg_re]
    simp [Complex.ofReal_neg, mul_comm]
  rw [← hpair]
  calc
    _ ≤ ‖⟪pekarDerivativeField [], R⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖pekarDerivativeField []‖ * ‖R‖ := norm_inner_le_norm _ _
    _ ≤ ‖pekarChosenField‖ * (‖y‖ ^ 3 * pekarDerivativeNormSum 3 [j]) := by
      rw [pekarDerivativeField_nil]
      exact mul_le_mul_of_nonneg_left hR (norm_nonneg _)

/-- The coupling-independent finite constant for scalar translation
remainders. It is determined entirely by the original Pekar field. -/
def pekarTranslationPairingCubicConstant : ℝ :=
  ‖pekarChosenField‖ * ∑ j : Fin 3, pekarDerivativeNormSum 3 [j]

theorem pekarTranslationPairingCubicConstant_nonneg :
    0 ≤ pekarTranslationPairingCubicConstant := by
  exact mul_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun j _ => pekarDerivativeNormSum_nonneg _ _))

/-- Cubic remainders may be paired with an arbitrary real direction. -/
theorem pekarDerivativeTranslationPairing_sum_remainder (P y : Spatial.EuclideanSpace3) :
    |∑ j : Fin 3, P j *
      (pekarDerivativeTranslationPairing j y - pekarFieldTranslationGramConstant * y j)| ≤
      pekarTranslationPairingCubicConstant * ‖P‖ * ‖y‖ ^ 3 := by
  calc
    _ ≤ ∑ j : Fin 3, |P j *
        (pekarDerivativeTranslationPairing j y - pekarFieldTranslationGramConstant * y j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 3, ‖P‖ * (‖pekarChosenField‖ * (‖y‖ ^ 3 * pekarDerivativeNormSum 3 [j])) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (spatialCoordinate_abs_le_norm P j)
        (pekarDerivativeTranslationPairing_cubic_remainder j y) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by
      simp only [pekarTranslationPairingCubicConstant, ← Finset.mul_sum]
      ring

end Spatial
