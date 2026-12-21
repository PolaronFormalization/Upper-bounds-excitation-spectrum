import ExcitationUpperBound.Trial.Translation.TranslationDerivatives
import ExcitationUpperBound.Trial.Momentum.MomentumDressingAlgebra
import ExcitationUpperBound.Pekar.OverlapSeparation
import Mathlib.Tactic.FieldSimp

/-!
# Global separation of the actual Pekar translation orbit

The source's overlap separation concerns the square of the field. A
pointwise difference-of-squares estimate transfers it to the field itself.
Near zero, the actual L² Taylor remainder and the exact derivative Gram
matrix give the quadratic bound.
-/

noncomputable section

namespace Spatial

open Analysis MeasureTheory
open scoped BigOperators InnerProductSpace

/-- The translation defect of the physical Pekar field. -/
def pekarTranslationDefect (y : Spatial.EuclideanSpace3) : ℝ :=
  ‖pekarChosenField - lpTranslation 2 y pekarChosenField‖ ^ 2

theorem pekarTranslationDefect_nonneg (y : Spatial.EuclideanSpace3) : 0 ≤ pekarTranslationDefect y :=
  sq_nonneg _

/-- The first translation derivative has the exact scalar Gram norm. -/
theorem pekarTranslation_linear_norm_sq (y : Spatial.EuclideanSpace3) :
    ‖∑ j : Fin 3, y j • pekarDerivativeField [j]‖ ^ 2 =
      pekarFieldTranslationGramConstant * ‖y‖ ^ 2 := by
  have he : (∑ j : Fin 3, y j • pekarDerivativeField [j]) =
      hessianRealFieldInclusion (∑ j : Fin 3, y j • pekarFieldOrdinaryWordL2 [j]) := by
    simp only [map_sum, map_smul, pekarDerivativeField]
  rw [he, norm_hessianRealFieldInclusion]
  exact norm_sq_sum_smul_of_diagonal_gram
    (fun j => pekarFieldOrdinaryWordL2 [j]) _ pekarFieldDerivative_gram y

/-- A positive quadratic lower bound holds in a fixed neighborhood of zero. -/
theorem pekarTranslationDefect_local_lower :
    ∃ r : ℝ, 0 < r ∧ ∀ y : Spatial.EuclideanSpace3, ‖y‖ ≤ r →
      (pekarFieldTranslationGramConstant / 4) * ‖y‖ ^ 2 ≤ pekarTranslationDefect y := by
  let G := pekarFieldTranslationGramConstant
  let C := pekarDerivativeNormSum 2 []
  let r := Real.sqrt G / (2 * (C + 1))
  have hG : 0 < G := pekarFieldTranslationGramConstant_pos
  have hC : 0 ≤ C := pekarDerivativeNormSum_nonneg _ _
  have hs : 0 < Real.sqrt G := Real.sqrt_pos.mpr hG
  have hs2 : (Real.sqrt G) ^ 2 = G := Real.sq_sqrt hG.le
  refine ⟨r, div_pos hs (by positivity), ?_⟩
  intro y hy
  have hsmall : C * ‖y‖ ≤ Real.sqrt G / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp hy
    nlinarith only [h, norm_nonneg y]
  let V := ∑ j : Fin 3, y j • pekarDerivativeField [j]
  have hV : ‖V‖ = Real.sqrt G * ‖y‖ := by
    have hv := pekarTranslation_linear_norm_sq y
    change ‖V‖ ^ 2 = G * ‖y‖ ^ 2 at hv
    have hp : 0 ≤ Real.sqrt G * ‖y‖ := mul_nonneg hs.le (norm_nonneg _)
    nlinarith [norm_nonneg V, sq_nonneg (‖V‖ - Real.sqrt G * ‖y‖)]
  have hrem := pekarTranslation_first_remainder [] y
  simp only [pekarDerivativeField_nil] at hrem
  have hn : ‖V‖ ≤ ‖pekarChosenField - lpTranslation 2 y pekarChosenField‖ + C * ‖y‖ ^ 2 := by
    have htri := norm_sub_le_norm_sub_add_norm_sub
      V (pekarChosenField - lpTranslation 2 y pekarChosenField) 0
    have he : V - (pekarChosenField - lpTranslation 2 y pekarChosenField) =
        lpTranslation 2 y pekarChosenField - pekarChosenField + V := by abel
    rw [sub_zero, sub_zero, he] at htri
    change ‖lpTranslation 2 y pekarChosenField - pekarChosenField + V‖ ≤ ‖y‖ ^ 2 * C at hrem
    linarith only [htri, hrem]
  rw [hV] at hn
  have hm := mul_le_mul_of_nonneg_right hsmall (norm_nonneg y)
  have hlo : (Real.sqrt G / 2) * ‖y‖ ≤
      ‖pekarChosenField - lpTranslation 2 y pekarChosenField‖ := by
    nlinarith only [hn, hm]
  have hsq := mul_self_le_mul_self (by positivity : 0 ≤ (Real.sqrt G / 2) * ‖y‖) hlo
  change (G / 4) * ‖y‖ ^ 2 ≤ ‖pekarChosenField - lpTranslation 2 y pekarChosenField‖ ^ 2
  nlinarith only [hsq, hs2]

/-- Boundedness of the field controls the translation defect of its square
by the defect of the actual field. -/
theorem pekarFieldSquare_translation_norm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ y : Spatial.EuclideanSpace3,
      ‖pekarFieldSquareL2 - lpTranslation 2 y pekarFieldSquareL2‖ ≤
        C * ‖pekarChosenField - lpTranslation 2 y pekarChosenField‖ := by
  obtain ⟨B, hB, hb⟩ := pekarFieldConvolutionRepresentative_bounded
  refine ⟨2 * B + 1, by positivity, ?_⟩
  intro y
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hp := (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) y).quasiMeasurePreserving
  filter_upwards [Lp.coeFn_sub pekarFieldSquareL2 (lpTranslation 2 y pekarFieldSquareL2),
    Lp.coeFn_sub pekarChosenField (lpTranslation 2 y pekarChosenField),
    pekarFieldSquareL2_ae, pekarChosenField_ae_convolution,
    lpTranslation_ae 2 y pekarFieldSquareL2, lpTranslation_ae 2 y pekarChosenField,
    hp.ae pekarFieldSquareL2_ae, hp.ae pekarChosenField_ae_convolution] with x hs hf hsq hφ htS htφ hsqy hφy
  rw [hs, hf]
  simp only [Pi.sub_apply]
  rw [hsq, hφ, htS, htφ, hsqy, hφy]
  simp only [pekarFieldSquareValue, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [sq_sub_sq, abs_mul]
  have ha : |pekarFieldConvolutionRepresentative x + pekarFieldConvolutionRepresentative (x - y)| ≤
      2 * B + 1 := by
    have h := abs_add_le (pekarFieldConvolutionRepresentative x) (pekarFieldConvolutionRepresentative (x - y))
    linarith only [h, hb x, hb (x - y)]
  exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

/-- A uniform positive translation defect on every exterior of a ball.
This uses the proved no-period and overlap-decay results through the source
square-field separation, with the transfer above made explicit. -/
theorem pekarTranslationDefect_exterior_lower (r : ℝ) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : Spatial.EuclideanSpace3, r ≤ ‖y‖ → c ≤ pekarTranslationDefect y := by
  obtain ⟨C, hC, hbound⟩ := pekarFieldSquare_translation_norm_bound
  obtain ⟨γ, hγ, hsep⟩ := pekarTranslatedOverlap_reference_separated r hr
  refine ⟨4 * γ / C ^ 2, by positivity, ?_⟩
  intro y hy
  have hs := hsep (-y) (by simpa only [norm_neg] using hy)
  rw [pekarTranslatedOverlap_reference_defect, neg_neg] at hs
  have hn := hbound y
  have hsq := mul_self_le_mul_self (norm_nonneg _) hn
  apply (div_le_iff₀ (sq_pos_of_pos hC)).mpr
  unfold pekarTranslationDefect
  nlinarith only [hs, hsq]

/-- The actual field translation defect has a global nondegenerate
quadratic minimum, with no localization or spectral hypothesis. -/
theorem pekarTranslationDefect_global_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ y : Spatial.EuclideanSpace3,
      c * min (‖y‖ ^ 2) 1 ≤ pekarTranslationDefect y := by
  obtain ⟨r, hr, hlocal⟩ := pekarTranslationDefect_local_lower
  obtain ⟨c, hc, hfar⟩ := pekarTranslationDefect_exterior_lower r hr
  let c₀ := min (pekarFieldTranslationGramConstant / 4) c
  have hc₀ : 0 < c₀ := lt_min (by positivity [pekarFieldTranslationGramConstant_pos]) hc
  refine ⟨c₀, hc₀, ?_⟩
  intro y
  by_cases hy : ‖y‖ ≤ r
  · calc
      _ ≤ (pekarFieldTranslationGramConstant / 4) * ‖y‖ ^ 2 :=
        mul_le_mul (min_le_left _ _) (min_le_left _ _)
          (le_min (sq_nonneg _) zero_le_one) (by positivity [pekarFieldTranslationGramConstant_pos])
      _ ≤ _ := hlocal y hy
  · calc
      _ ≤ c * 1 := mul_le_mul (min_le_right _ _) (min_le_right _ _)
        (le_min (sq_nonneg _) zero_le_one) hc.le
      _ ≤ _ := by simpa only [mul_one] using hfar y (le_of_not_ge hy)

end Spatial
