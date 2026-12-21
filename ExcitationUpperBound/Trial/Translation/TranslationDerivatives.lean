import ExcitationUpperBound.Trial.FieldDerivativeSobolev
import ExcitationUpperBound.Analysis.Sobolev.SobolevTranslationLipschitz
import ExcitationUpperBound.Analysis.Gaussian.CubicTaylorRemainder
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr

/-!
# Derivatives of the actual Pekar translation orbit

The finite sums below are actual derivatives in the original complex L²
space. They use the ordinary derivative words of the smooth Pekar field.
No formal Taylor expansion or additional regularity hypothesis is used.
-/

noncomputable section

namespace Spatial

open Analysis MeasureTheory
open scoped BigOperators InnerProductSpace

/-- The complex L² class of an ordinary derivative word of the Pekar field. -/
def pekarDerivativeField (w : List (Fin 3)) : OnePhonon :=
  hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 w)

@[simp] theorem pekarDerivativeField_nil : pekarDerivativeField [] = pekarChosenField :=
  pekarFieldOrdinaryWordL2_nil_inclusion

@[simp] theorem pekarDerivativeField_norm (w : List (Fin 3)) :
    ‖pekarDerivativeField w‖ = ‖pekarFieldOrdinaryWordL2 w‖ :=
  norm_hessianRealFieldInclusion _

/-- Full Fréchet differentiability of translation for an arbitrary member
of the actual first Sobolev graph. -/
theorem sobolev_translation_hasFDerivAt (u : SobolevWeakSpace 1) (a : Spatial.EuclideanSpace3) :
    HasFDerivAt (fun y => lpTranslation 2 y (u.val (SobolevMultiIndex.zero 1)))
      (axisDerivativeCLM (fun j => -lpTranslation 2 a (u.val (sobolevFirstIndex j)))) a := by
  refine axisDerivative_hasFDerivAt
    (f := fun y : Spatial.EuclideanSpace3 => lpTranslation 2 y (u.val (SobolevMultiIndex.zero 1)))
    (d := fun j y => -lpTranslation 2 y (u.val (sobolevFirstIndex j)))
    (fun j y => lpTranslation_sobolev_axis_hasDerivAt u j y) ?_ a
  intro j
  exact ((continuous_lpTranslation 2 (by norm_num)).comp
    (continuous_id.prodMk continuous_const)).neg

/-- Directional derivative along an arbitrary translation line. -/
theorem pekarTranslationLine_hasDerivAt
    (w : List (Fin 3)) (y : Spatial.EuclideanSpace3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => lpTranslation 2 (s • y) (pekarDerivativeField w))
      (-(∑ j : Fin 3, y j • lpTranslation 2 (t • y) (pekarDerivativeField (j :: w)))) t := by
  have h := (sobolev_translation_hasFDerivAt (pekarFieldWordSobolev w) (t • y)).comp_hasDerivAt
    t ((hasDerivAt_id t).smul_const y)
  simp only [pekarFieldWordSobolev_zero, pekarFieldWordSobolev_first,
    axisDerivativeCLM_apply, one_smul, smul_neg, Finset.sum_neg_distrib] at h
  exact h

/-- The successive derivatives of the translation line, with the minus
sign dictated by `T_y f(x) = f(x-y)`. -/
def pekarTranslationLineDerivative (y : Spatial.EuclideanSpace3) :
    ℕ → List (Fin 3) → ℝ → OnePhonon
  | 0, w, t => lpTranslation 2 (t • y) (pekarDerivativeField w)
  | n + 1, w, t => -∑ j : Fin 3, y j • pekarTranslationLineDerivative y n (j :: w) t

/-- These finite sums are the actual successive L² derivatives. -/
theorem pekarTranslationLineDerivative_hasDerivAt
    (y : Spatial.EuclideanSpace3) (n : ℕ) (w : List (Fin 3)) (t : ℝ) :
    HasDerivAt (pekarTranslationLineDerivative y n w)
      (pekarTranslationLineDerivative y (n + 1) w t) t := by
  induction n generalizing w with
  | zero => exact pekarTranslationLine_hasDerivAt w y t
  | succ n ih =>
    exact (HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) =>
      (ih (j :: w)).const_smul (y j))).neg

/-- A finite sum of the norms of all derivatives of the indicated order. -/
def pekarDerivativeNormSum : ℕ → List (Fin 3) → ℝ
  | 0, w => ‖pekarDerivativeField w‖
  | n + 1, w => ∑ j : Fin 3, pekarDerivativeNormSum n (j :: w)

theorem pekarDerivativeNormSum_nonneg (n : ℕ) (w : List (Fin 3)) :
    0 ≤ pekarDerivativeNormSum n w := by
  induction n generalizing w with
  | zero => exact norm_nonneg _
  | succ n ih => exact Finset.sum_nonneg (fun j _ => ih (j :: w))

/-- A uniform derivative bound along the entire line. The constant is a
finite sum of norms of actual ordinary derivatives. -/
theorem pekarTranslationLineDerivative_norm_le
    (y : Spatial.EuclideanSpace3) (n : ℕ) (w : List (Fin 3)) (t : ℝ) :
    ‖pekarTranslationLineDerivative y n w t‖ ≤ ‖y‖ ^ n * pekarDerivativeNormSum n w := by
  induction n generalizing w with
  | zero => simp [pekarTranslationLineDerivative, pekarDerivativeNormSum]
  | succ n ih =>
    rw [pekarTranslationLineDerivative, norm_neg]
    calc
      _ ≤ ∑ j : Fin 3, ‖y j • pekarTranslationLineDerivative y n (j :: w) t‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j : Fin 3, ‖y‖ * (‖y‖ ^ n * pekarDerivativeNormSum n (j :: w)) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (spatialCoordinate_abs_le_norm y j) (ih (j :: w))
          (norm_nonneg _) (norm_nonneg _)
      _ = ‖y‖ ^ (n + 1) * pekarDerivativeNormSum (n + 1) w := by
        simp only [pekarDerivativeNormSum, ← Finset.mul_sum]
        ring

/-- Each derivative is continuously differentiable; this also records the
continuity needed in interval integration. -/
theorem pekarTranslationLineDerivative_continuous
    (y : Spatial.EuclideanSpace3) (n : ℕ) (w : List (Fin 3)) :
    Continuous (pekarTranslationLineDerivative y n w) :=
  continuous_iff_continuousAt.mpr (fun t =>
    (pekarTranslationLineDerivative_hasDerivAt y n w t).continuousAt)

/-- A first Taylor remainder estimate in the original field Hilbert space.
The nonoptimal numerical constant avoids introducing unnecessary scalar
Taylor infrastructure. -/
theorem pekarTranslation_first_remainder
    (w : List (Fin 3)) (y : Spatial.EuclideanSpace3) :
    ‖lpTranslation 2 y (pekarDerivativeField w) - pekarDerivativeField w +
      ∑ j : Fin 3, y j • pekarDerivativeField (j :: w)‖ ≤
      ‖y‖ ^ 2 * pekarDerivativeNormSum 2 w := by
  let F := pekarTranslationLineDerivative y 0 w
  let F₁ := pekarTranslationLineDerivative y 1 w
  let F₂ := pekarTranslationLineDerivative y 2 w
  let C := ‖y‖ ^ 2 * pekarDerivativeNormSum 2 w
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) (pekarDerivativeNormSum_nonneg _ _)
  have hfirst (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖F₁ t - F₁ 0‖ ≤ C := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s (_ : s ∈ Set.Icc (0 : ℝ) 1) =>
        (pekarTranslationLineDerivative_hasDerivAt y 1 w s).hasDerivWithinAt)
      (fun s (_ : s ∈ Set.Ico (0 : ℝ) 1) =>
        pekarTranslationLineDerivative_norm_le y 2 w s) t ht
    exact h.trans (by simpa only [sub_zero, mul_one] using mul_le_mul_of_nonneg_left ht.2 hC)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t => F t - t • F₁ 0)
    (f' := fun t => F₁ t - F₁ 0)
    (fun t _ => by simpa only [one_smul, id_eq] using
      ((pekarTranslationLineDerivative_hasDerivAt y 0 w t).fun_sub
      ((hasDerivAt_id t).smul_const (F₁ 0))).hasDerivWithinAt)
    (fun t ht => hfirst t (Set.Ico_subset_Icc_self ht))
  simpa [F, F₁, C, pekarTranslationLineDerivative, zero_smul, lpTranslation_zero,
    sub_neg_eq_add, sub_add_eq_add_sub] using h

/-- The second Taylor polynomial has a cubic Hilbert-space remainder.
The displayed derivatives are the actual previously identified L² derivatives. -/
theorem pekarTranslation_second_remainder
    (w : List (Fin 3)) (y : Spatial.EuclideanSpace3) :
    ‖pekarTranslationLineDerivative y 0 w 1 -
      pekarTranslationLineDerivative y 0 w 0 -
      pekarTranslationLineDerivative y 1 w 0 -
      (1 / 2 : ℝ) • pekarTranslationLineDerivative y 2 w 0‖ ≤
      ‖y‖ ^ 3 * pekarDerivativeNormSum 3 w :=
  cubic_taylor_remainder_bound
    (pekarTranslationLineDerivative y 0 w)
    (pekarTranslationLineDerivative y 1 w)
    (pekarTranslationLineDerivative y 2 w)
    (pekarTranslationLineDerivative y 3 w)
    (‖y‖ ^ 3 * pekarDerivativeNormSum 3 w)
    (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pekarDerivativeNormSum_nonneg _ _))
    (pekarTranslationLineDerivative_hasDerivAt y 0 w)
    (pekarTranslationLineDerivative_hasDerivAt y 1 w)
    (pekarTranslationLineDerivative_hasDerivAt y 2 w)
    (fun t _ => pekarTranslationLineDerivative_norm_le y 3 w t)

end Spatial
