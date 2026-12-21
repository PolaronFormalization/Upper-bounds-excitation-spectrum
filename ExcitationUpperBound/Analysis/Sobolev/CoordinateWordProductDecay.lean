import ExcitationUpperBound.Analysis.CoordinateProductRule
import ExcitationUpperBound.Analysis.Sobolev.SobolevWeakDerivatives

/-! The already proved three-axis Leibniz formula controls the exponential
weight of any coordinate word, by permutation at finite smoothness order. -/
noncomputable section
open Finset
open scoped ContDiff
namespace Spatial.Analysis

lemma coordinateWord_count_sum (w : List (Fin 3)) :
    w.count 0 + w.count 1 + w.count 2 = w.length := by
  induction w with
  | nil => simp
  | cons j w ih =>
    fin_cases j <;> simp [List.count_cons] <;> omega

lemma coordinateWordDerivative_eq_block {f : Spatial.EuclideanSpace3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (w : List (Fin 3)) :
    coordinateWordDerivative w f =
      coordinateBlockDerivative (w.count 0) (w.count 1) (w.count 2) f := by
  have hp : w.Perm (List.replicate (w.count 0) 0 ++
      List.replicate (w.count 1) 1 ++ List.replicate (w.count 2) 2) := by
    apply List.perm_iff_count.mpr
    intro j
    fin_cases j <;> simp [List.count_replicate]
  exact coordinateWordDerivative_perm hp (hf.of_le (by simp)) le_rfl

/-- Finite Leibniz preserves the exponent when one factor has bounded
admitted derivatives and the other has exponentially bounded derivatives. -/
theorem exists_coordinateWord_product_exponential_bound
    (f g : Spatial.EuclideanSpace3 → ℂ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfb : ∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖coordinateWordDerivative w f x‖ ≤ B)
    (a : ℝ) (n : ℕ)
    (hgb : ∀ w : List (Fin 3), w.length ≤ n → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x, ‖coordinateWordDerivative w g x‖ ≤ B * Real.exp (-a * ‖x‖))
    (w : List (Fin 3)) (hw : w.length ≤ n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖coordinateWordDerivative w (fun y => f y * g y) x‖ ≤ B * Real.exp (-a * ‖x‖) := by
  let p := w.count 0
  let q := w.count 1
  let r := w.count 2
  have horder : p + q + r ≤ n := (coordinateWord_count_sum w).trans_le hw
  choose A hA hAb using hfb
  have hrem (i j k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖coordinateBlockDerivative (p - i) (q - j) (r - k) g x‖ ≤ B * Real.exp (-a * ‖x‖) := by
    apply hgb
    simp only [List.length_append, List.length_replicate]
    omega
  choose B hB hBb using hrem
  let v : ℕ → ℕ → ℕ → List (Fin 3) :=
    fun i j k => List.replicate i 0 ++ List.replicate j 1 ++ List.replicate k 2
  let c := fun i j k => (p.choose i : ℂ) * (q.choose j : ℂ) * (r.choose k : ℂ)
  let D := ∑ i ∈ range (p + 1), ∑ j ∈ range (q + 1), ∑ k ∈ range (r + 1),
    ‖c i j k‖ * A (v i j k) * B i j k
  have hD : 0 ≤ D := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    apply sum_nonneg
    intro k _
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (hA _)) (hB i j k)
  refine ⟨D, hD, ?_⟩
  intro x
  rw [coordinateWordDerivative_eq_block (hf.mul hg) w]
  change ‖coordinateBlockDerivative p q r (fun y => f y * g y) x‖ ≤ D * Real.exp (-a * ‖x‖)
  rw [coordinateBlockDerivative_mul p q r (hf.of_le (by simp)) (hg.of_le (by simp))]
  change ‖∑ i ∈ range (p + 1), ∑ j ∈ range (q + 1), ∑ k ∈ range (r + 1),
      c i j k * (coordinateBlockDerivative i j k f x *
        coordinateBlockDerivative (p - i) (q - j) (r - k) g x)‖ ≤
    (∑ i ∈ range (p + 1), ∑ j ∈ range (q + 1), ∑ k ∈ range (r + 1),
      ‖c i j k‖ * A (v i j k) * B i j k) * Real.exp (-a * ‖x‖)
  simp_rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ ?_
  intro i _
  refine norm_sum_le_of_le _ ?_
  intro j _
  refine norm_sum_le_of_le _ ?_
  intro k _
  rw [norm_mul, norm_mul]
  have hfa : ‖coordinateBlockDerivative i j k f x‖ ≤ A (v i j k) := hAb (v i j k) x
  have hmul := mul_le_mul hfa (hBb i j k x)
    (norm_nonneg (coordinateBlockDerivative (p - i) (q - j) (r - k) g x)) (hA _)
  have hcalc : ‖c i j k‖ *
      (‖coordinateBlockDerivative i j k f x‖ *
        ‖coordinateBlockDerivative (p - i) (q - j) (r - k) g x‖) ≤
      ‖c i j k‖ * A (v i j k) * B i j k * Real.exp (-a * ‖x‖) :=
    (mul_le_mul_of_nonneg_left hmul (norm_nonneg (c i j k))).trans_eq (by ring)
  simpa only [c, norm_mul, mul_assoc] using hcalc

end Spatial.Analysis
