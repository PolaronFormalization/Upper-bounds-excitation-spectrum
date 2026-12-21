module

public import ExcitationUpperBound.Variational.RayleighQuotientBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar parameter choices for the parabolic upper bound

The small exponents are chosen before the coupling, momentum, and finite
squeezing cutoff. These lemmas discharge the scalar choices in Section 7.2
and the Gram-error absorption in Section 7.3 of the blueprint.
-/

public section

namespace Spatial

open Filter
open scoped Topology

/-- The exponent used in the analytic estimates is positive and at most a
quarter, while remaining no larger than the requested final exponent. -/
noncomputable def parabolicErrorExponent (ε : ℝ) : ℝ := min ε (1 / 4)

theorem parabolicErrorExponent_bounds {ε : ℝ} (hε : 0 < ε) :
    0 < parabolicErrorExponent ε ∧
      parabolicErrorExponent ε ≤ ε ∧ parabolicErrorExponent ε ≤ 1 / 4 := by
  exact ⟨lt_min hε (by norm_num), min_le_left _ _, min_le_right _ _⟩

/-- The low-number cutoff exponent includes the loss from every word used
for source occupations of particle number at most `m`. -/
noncomputable def numberTruncationExponent (m : ℕ) (ε : ℝ) : ℝ :=
  min (1 / 8) (parabolicErrorExponent ε / (2 * (4 * (m : ℝ) + 40)))

theorem numberTruncationExponent_bounds (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < numberTruncationExponent m ε ∧
      numberTruncationExponent m ε ≤ 1 / 8 ∧
      (4 * (m : ℝ) + 40) * numberTruncationExponent m ε ≤
        parabolicErrorExponent ε / 2 := by
  have hB : 0 < 4 * (m : ℝ) + 40 := by positivity
  have hdenom : 0 < 2 * (4 * (m : ℝ) + 40) := mul_pos (by norm_num) hB
  refine ⟨lt_min (by norm_num)
    (div_pos (parabolicErrorExponent_bounds hε).1 hdenom), min_le_left _ _, ?_⟩
  have h := (le_div_iff₀ hdenom).mp
    (min_le_right (1 / 8 : ℝ)
      (parabolicErrorExponent ε / (2 * (4 * (m : ℝ) + 40))))
  change (4 * (m : ℝ) + 40) *
    min (1 / 8) (parabolicErrorExponent ε / (2 * (4 * (m : ℝ) + 40))) ≤ _
  nlinarith only [h]

/-- A fixed positive truncation exponent eventually makes the low-number
cutoff exceed every fixed word degree. -/
theorem exists_numberTruncation_threshold (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (degree : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ α ≥ A,
      degree ≤ α ^ numberTruncationExponent m ε := by
  have hev : ∀ᶠ α : ℝ in atTop, degree ≤ α ^ numberTruncationExponent m ε :=
    (tendsto_rpow_atTop (numberTruncationExponent_bounds m hε).1).eventually
      (eventually_ge_atTop degree)
  obtain ⟨A, hA⟩ := eventually_atTop.mp hev
  exact ⟨max 1 A, le_max_left _ _, fun α hα => hA α ((le_max_right _ _).trans hα)⟩

/-- At `L = α`, the Gram error is bounded by a decaying relative error
times the reference `α⁻³` norm scale. -/
theorem gramError_le_decaying_gaussianCoefficient
    {α σ C : ℝ} (hα : 1 ≤ α) (hσ : σ ≤ 1 / 4) (hC : 0 ≤ C) :
    C * α ^ (1 / 2 : ℝ) * α ^ (-4 + σ) ≤
      (C * α ^ (-1 / 4 : ℝ)) * α ^ (-3 : ℝ) := by
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  calc
    C * α ^ (1 / 2 : ℝ) * α ^ (-4 + σ) =
        C * α ^ (-7 / 2 + σ) := by
      rw [mul_assoc, ← Real.rpow_add hαpos]
      congr 2
      ring
    _ ≤ C * α ^ (-13 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hα (by linarith)) hC
    _ = (C * α ^ (-1 / 4 : ℝ)) * α ^ (-3 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hαpos]
      norm_num

/-- A positive Gaussian coefficient eventually dominates the Gram error.
The threshold is chosen independently of the momentum and squeezing count. -/
theorem exists_gramError_threshold
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ α ≥ A, ∀ σ ≤ (1 / 4 : ℝ),
      C * α ^ (1 / 2 : ℝ) * α ^ (-4 + σ) ≤
        (c / 2) * α ^ (-3 : ℝ) := by
  have hdecay : Tendsto (fun α : ℝ => C * α ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => C) atTop (𝓝 C)).mul
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4))
    simpa only [neg_div, mul_zero] using h
  have hev : ∀ᶠ α : ℝ in atTop, C * α ^ (-1 / 4 : ℝ) < c / 2 :=
    hdecay.eventually (gt_mem_nhds (by linarith))
  obtain ⟨A, hA⟩ := eventually_atTop.mp hev
  refine ⟨max 1 A, le_max_left _ _, ?_⟩
  intro α hα σ hσ
  have hαone : 1 ≤ α := (le_max_left _ _).trans hα
  have hsmall := (hA α ((le_max_right _ _).trans hα)).le
  exact (gramError_le_decaying_gaussianCoefficient hαone hσ hC).trans
    (mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg (by linarith) _))

/-- Effective and physical errors combine at the final requested power. -/
theorem combinedParabolicError_le
    {α σ ε effectiveError physicalError : ℝ}
    (hα : 1 ≤ α) (hε : 0 ≤ ε) (hσε : σ ≤ ε)
    (heffective : 0 ≤ effectiveError) (hphysical : 0 ≤ physicalError) :
    α ^ (-2 : ℝ) * (effectiveError * α ^ (-1 / 2 : ℝ)) +
        physicalError * α ^ (-5 / 2 + σ) ≤
      (effectiveError + physicalError) * α ^ (-5 / 2 + ε) := by
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hpower : α ^ (-2 : ℝ) * (effectiveError * α ^ (-1 / 2 : ℝ)) =
      effectiveError * α ^ (-5 / 2 : ℝ) := by
    rw [mul_left_comm, ← Real.rpow_add hαpos]
    norm_num
  rw [hpower, add_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ heffective
    apply Real.rpow_le_rpow_of_exponent_le hα
    linarith
  · exact mul_le_mul_of_nonneg_left
      (parabolicErrorPower_le_of_exponent_le hα hσε) hphysical

end Spatial
