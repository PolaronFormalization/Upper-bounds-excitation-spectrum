module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Centered energy bounds and matched-cutoff errors

These are the scalar deductions in Section 7.4 of the parabolic min–max
blueprint. Keeping the leading coefficient multiplied by the actual trial
norm avoids imposing an unjustified sign condition on that coefficient.
The physical numerator and norm estimates must be proved before applying
these lemmas to a trial vector.
-/

public section

namespace Spatial

/-- Divide a centered numerator bound using a positive lower bound for the
actual denominator. The leading coefficient may have either sign. -/
theorem rayleighQuotient_le_of_centeredBound
    {energy leading remainder normSq normLower : ℝ}
    (hpositive : 0 < normLower) (hnorm : normLower ≤ normSq)
    (hremainder : 0 ≤ remainder)
    (henergy : energy ≤ leading * normSq + remainder) :
    energy / normSq ≤ leading + remainder / normLower := by
  have hnorm_positive : 0 < normSq := lt_of_lt_of_le hpositive hnorm
  calc
    energy / normSq ≤ (leading * normSq + remainder) / normSq :=
      div_le_div_of_nonneg_right henergy hnorm_positive.le
    _ = leading + remainder / normSq := by
      simp [add_div, ne_of_gt hnorm_positive]
    _ ≤ leading + remainder / normLower :=
      add_le_add le_rfl
        (div_le_div_of_nonneg_left hremainder hpositive hnorm)

/-- Specialize the denominator estimate to the Gaussian trial norm
`c / (2 * α^3)`. This is a purely scalar consequence of the Gram lower bound. -/
theorem rayleighQuotient_le_of_gaussianNormBound
    {α c energy leading remainder normSq : ℝ}
    (hα : 0 < α) (hc : 0 < c)
    (hnorm : c / (2 * α ^ 3) ≤ normSq)
    (hremainder : 0 ≤ remainder)
    (henergy : energy ≤ leading * normSq + remainder) :
    energy / normSq ≤ leading + (2 / c) * α ^ 3 * remainder := by
  have hpositive : 0 < c / (2 * α ^ 3) :=
    div_pos hc (mul_pos (by norm_num) (pow_pos hα 3))
  calc
    energy / normSq ≤ leading + remainder / (c / (2 * α ^ 3)) :=
      rayleighQuotient_le_of_centeredBound hpositive hnorm hremainder henergy
    _ = leading + (2 / c) * α ^ 3 * remainder := by
      field_simp

/-- At ultraviolet cutoff `L = α`, the two physical error monomials have
the same power. Exponents here are real powers, as in the blueprint. -/
theorem ultravioletError_at_matchedCutoff (α σ : ℝ) (hα : 0 < α) :
    α ^ σ *
        (α ^ (-1 / 2 : ℝ) * α ^ (-2 : ℝ) +
          α ^ (1 / 2 : ℝ) * α ^ (-3 : ℝ)) =
      2 * α ^ (-5 / 2 + σ) := by
  have hfirst : α ^ (-1 / 2 : ℝ) * α ^ (-2 : ℝ) = α ^ (-5 / 2 : ℝ) := by
    rw [← Real.rpow_add hα]
    norm_num
  have hsecond : α ^ (1 / 2 : ℝ) * α ^ (-3 : ℝ) = α ^ (-5 / 2 : ℝ) := by
    rw [← Real.rpow_add hα]
    norm_num
  rw [hfirst, hsecond]
  calc
    α ^ σ * (α ^ (-5 / 2 : ℝ) + α ^ (-5 / 2 : ℝ)) =
        2 * (α ^ σ * α ^ (-5 / 2 : ℝ)) := by ring
    _ = 2 * α ^ (-5 / 2 + σ) := by
      rw [← Real.rpow_add hα, add_comm σ]

/-- Once `α ≥ 1`, an error proved with exponent `σ ≤ ε` has the requested
upper bound with exponent `ε`. -/
theorem parabolicErrorPower_le_of_exponent_le
    {α σ ε : ℝ} (hα : 1 ≤ α) (hexponent : σ ≤ ε) :
    α ^ (-5 / 2 + σ) ≤ α ^ (-5 / 2 + ε) := by
  exact Real.rpow_le_rpow_of_exponent_le hα (add_le_add le_rfl hexponent)

end Spatial
