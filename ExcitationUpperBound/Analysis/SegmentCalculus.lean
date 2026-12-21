import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The segment fundamental theorem and norm estimate used by
blueprint `CompactTestCalculus`. All differentiation is over the reals.
-/
noncomputable section
open MeasureTheory Set
open scoped ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

namespace Differentiable

/-- The derivative along the affine segment is the Fréchet derivative applied to
the displacement, with no unit-direction normalization. -/
theorem segment_hasDerivAt {f : E → F} (hf : Differentiable ℝ f)
    (x h : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • h)) (fderiv ℝ f (x + t • h) h) t := by
  have hs : HasDerivAt (fun s : ℝ => x + s • h) h t := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id t).smul_const h).const_add x)
  exact (hf (x + t • h)).hasFDerivAt.comp_hasDerivAt t hs

end Differentiable

namespace ContDiff

/-- The segment derivative is integrable because it is continuous. -/
theorem continuous_segment_derivative {f : E → F} (hf : ContDiff ℝ 1 f)
    (x h : E) : Continuous (fun t : ℝ => fderiv ℝ f (x + t • h) h) :=
  ((hf.continuous_fderiv (by norm_num)).comp
    (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const

/-- The exact Banach-valued segment fundamental theorem. -/
theorem segment_integral_eq_sub {f : E → F} (hf : ContDiff ℝ 1 f) (x h : E) :
    (∫ t in (0 : ℝ)..1, fderiv ℝ f (x + t • h) h) = f (x + h) - f x := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => Differentiable.segment_hasDerivAt hd x h t)
    ((continuous_segment_derivative hf x h).intervalIntegrable 0 1)
  simpa only [one_smul, zero_smul, add_zero] using hi

theorem segment_sub_eq_integral {f : E → F} (hf : ContDiff ℝ 1 f) (x h : E) :
    f (x + h) - f x = ∫ t in (0 : ℝ)..1, fderiv ℝ f (x + t • h) h :=
  (segment_integral_eq_sub hf x h).symm

/-- A derivative operator bound on this segment gives precisely the displacement
factor in the finite calculus estimate. -/
theorem segment_norm_sub_le {f : E → F} (hf : ContDiff ℝ 1 f) (x h : E) (M : ℝ)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ f (x + t • h)‖ ≤ M) :
    ‖f (x + h) - f x‖ ≤ M * ‖h‖ := by
  rw [segment_sub_eq_integral hf x h]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := M * ‖h‖)
    (f := fun t : ℝ => fderiv ℝ f (x + t • h) h) (fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
          (uIoc_subset_uIcc ht)
      exact ((fderiv ℝ f (x + t • h)).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right (hb t ht') (norm_nonneg h)))
  simpa only [sub_zero, abs_one, mul_one] using hi

end ContDiff
