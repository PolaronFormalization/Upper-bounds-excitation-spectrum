import StrongCoupling.Spatial.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

theorem memLp_two_of_graded_tail (f : Spatial.EuclideanSpace3 → ℝ)
    (hf : AEStronglyMeasurable f volume) (d : ℕ) (hd : 2 ≤ d)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C/(1+‖x‖)^d) :
    MemLp f 2 volume := by
  have hdim : (Module.finrank ℝ Spatial.EuclideanSpace3 : ℝ) < ((2*d:ℕ):ℝ) := by
    simp only [Spatial.EuclideanSpace3,finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast (by omega : 3 < 2*d)
  have hi : Integrable (fun x : Spatial.EuclideanSpace3 => C^2/(1+‖x‖)^(2*d)) volume := by
    have h := (integrable_one_add_norm (μ := (volume : Measure Spatial.EuclideanSpace3)) hdim).const_mul (C^2)
    convert h using 1
    funext x
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,div_eq_mul_inv]
  apply (memLp_two_iff_integrable_sq hf).mpr
  apply hi.mono' (hf.pow 2)
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change (f x)^2 ≤ C^2/(1+‖x‖)^(2*d)
  have hs := pow_le_pow_left₀ (abs_nonneg (f x)) (hb x) 2
  rw [sq_abs,div_pow,←pow_mul] at hs
  simpa only [Nat.mul_comm] using hs

end Spatial.Analysis
