module
public import ExcitationUpperBound.Analysis.Gaussian.GaussianMoments
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The exact Gaussian second moment from dominated scale differentiation. -/

public section

namespace Spatial

open MeasureTheory Filter
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Twice the Gaussian rate times its second moment equals the dimension
times its mass. Every differentiated integrand has an explicit Gaussian dominator. -/
theorem gaussianMoment_two_identity {b : ℝ} (hb : 0 < b) :
    2 * b * gaussianMoment (V := V) 2 b =
      (Module.finrank ℝ V : ℝ) * gaussianMoment (V := V) 0 b := by
  let F := fun a : ℝ => fun y : V => Real.exp (-b*a^2*‖y‖^2)
  let D := fun a : ℝ => fun y : V => -2*b*a*‖y‖^2*Real.exp (-b*a^2*‖y‖^2)
  let B := fun y : V => (3*b)*(‖y‖^2*Real.exp (-(b/4)*‖y‖^2))
  have hB : Integrable B := (gaussian_moment_integrable (V := V) 2 (by positivity : 0 < b/4)).const_mul (3*b)
  have hbound : ∀ᵐ y : V, ∀ a ∈ Set.Ioo (1/2 : ℝ) (3/2), ‖D a y‖ ≤ B y := by
    filter_upwards [] with y a ha
    have ha0 : 0 < a := by linarith [ha.1]
    have hsq : (1/4 : ℝ) ≤ a^2 := by nlinarith [ha.1]
    have he : Real.exp (-b*a^2*‖y‖^2) ≤ Real.exp (-(b/4)*‖y‖^2) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hb.le) (sq_nonneg ‖y‖)]
    have hneg : -2*b*a*‖y‖^2*Real.exp (-b*a^2*‖y‖^2) ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
      apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      apply mul_nonpos_of_nonpos_of_nonneg _ ha0.le
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hb.le
    calc
      ‖D a y‖ = (2*b*a)*(‖y‖^2*Real.exp (-b*a^2*‖y‖^2)) := by
        dsimp only [D]
        rw [Real.norm_eq_abs, abs_of_nonpos hneg]
        ring
      _ ≤ (3*b)*(‖y‖^2*Real.exp (-(b/4)*‖y‖^2)) :=
        mul_le_mul (by nlinarith [ha.2]) (mul_le_mul_of_nonneg_left he (sq_nonneg _))
          (by positivity) (by positivity)
      _ = B y := rfl
  have hdiff : ∀ᵐ y : V, ∀ a ∈ Set.Ioo (1/2 : ℝ) (3/2), HasDerivAt (fun s => F s y) (D a y) a := by
    filter_upwards [] with y a _ha
    convert! ((((hasDerivAt_id a).fun_pow 2).const_mul (-b)).mul_const (‖y‖^2)).exp using 1 <;>
      simp only [F, D, id_eq, Nat.reduceSub, pow_one, mul_one] <;> ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := B) (μ := (volume : Measure V))
    (Ioo_mem_nhds (by norm_num : (1/2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3/2))
    (Eventually.of_forall (fun a => (by fun_prop : Continuous (F a)).aestronglyMeasurable))
    (by simpa [F] using gaussian_norm_integrable (V := V) hb)
    (by fun_prop : Continuous (D 1)).aestronglyMeasurable hbound hB hdiff
  have hd : HasDerivAt (fun a => ∫ y, F a y) (-2*b*gaussianMoment (V := V) 2 b) 1 := by
    convert! h.2 using 1
    simp only [D, mul_one, one_pow]
    rw [show (fun y : V => -2*b*‖y‖^2*Real.exp (-b*‖y‖^2)) =
      (fun y => (-2*b)*(‖y‖^2*Real.exp (-b*‖y‖^2))) by funext y; ring,
      integral_const_mul]
    have hm := gaussianMoment_scaled (V := V) 2 hb (by norm_num : (0:ℝ) < 1)
    simpa only [one_pow, mul_one, inv_one, one_mul] using
      congrArg (fun t : ℝ => (-2*b)*t) hm.symm
  have href : HasDerivAt
      (fun a : ℝ => (a ^ Module.finrank ℝ V)⁻¹ * gaussianMoment (V := V) 0 b)
      (-(Module.finrank ℝ V : ℝ) * gaussianMoment (V := V) 0 b) 1 := by
    simpa using (((hasDerivAt_id (1:ℝ)).pow (Module.finrank ℝ V)).inv (by simp)).mul_const
      (gaussianMoment (V := V) 0 b)
  have heq : (fun a : ℝ => ∫ y, F a y) =ᶠ[𝓝 1]
      (fun a : ℝ => (a ^ Module.finrank ℝ V)⁻¹ * gaussianMoment (V := V) 0 b) := by
    filter_upwards [eventually_gt_nhds (by norm_num : (0:ℝ) < 1)] with a ha
    simpa only [F, pow_zero, one_mul, add_zero] using gaussianMoment_scaled (V := V) 0 hb ha
  have hu := hd.unique (href.congr_of_eventuallyEq heq)
  linarith only [hu]

end Spatial
