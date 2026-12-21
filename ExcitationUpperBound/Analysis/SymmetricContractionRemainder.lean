module
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Linarith

public section

namespace Spatial

/-- A symmetric contraction changes the squared norm only quadratically
in the distance from a vector that it fixes. -/
theorem symmetric_contraction_fixed_vector_norm_sq_difference
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (hsym : T.IsSymmetric) (hT : ‖T‖ ≤ 1)
    (v w : E) (hv : T v = v) :
    |‖T w‖ ^ 2 - ‖w‖ ^ 2| ≤ ‖w - v‖ ^ 2 := by
  have hn : ‖T (w - v)‖ ≤ ‖w - v‖ :=
    (T.le_opNorm _).trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hT (norm_nonneg (w - v)))
  have hsq := mul_self_le_mul_self (norm_nonneg _) hn
  have h₁ := norm_sub_sq_real (T w) v
  have h₂ := norm_sub_sq_real w v
  have he : T (w - v) = T w - v := by rw [map_sub, hv]
  rw [he] at hsq
  have hpair : inner ℝ (T w) v = inner ℝ w v := by
    calc
      _ = inner ℝ w (T v) := hsym w v
      _ = _ := by rw [hv]
  rw [hpair] at h₁
  apply abs_le.mpr
  constructor <;> nlinarith only [h₁, h₂, hsq, sq_nonneg ‖T w - v‖, sq_nonneg ‖w - v‖]

end Spatial
