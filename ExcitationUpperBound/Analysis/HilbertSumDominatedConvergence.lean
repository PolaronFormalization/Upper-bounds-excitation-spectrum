module
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public section

open Filter
open scoped Topology ENNReal

namespace Spatial.Analysis

/-- Dominated convergence in an arbitrary Hilbert sum, with an arbitrary
parameter filter. The majorant is the actual square-summable coordinate
bound; no summability of the unsquared norms is required. -/
theorem hilbertSum_tendsto_of_dominated_coordinates
    {A I : Type*} {E : I → Type*} [∀ i, NormedAddCommGroup (E i)]
    {l : Filter A} {z : A → lp E 2} {v : lp E 2} {c : I → ℝ}
    (hc : Summable (fun i => c i ^ 2))
    (hz : ∀ a i, ‖z a i‖ ≤ c i) (hv : ∀ i, ‖v i‖ ≤ c i)
    (ht : ∀ i, Tendsto (fun a => z a i) l (𝓝 (v i))) :
    Tendsto z l (𝓝 v) := by
  have hd (a : A) (i : I) : ‖z a i - v i‖ ^ 2 ≤ 4 * c i ^ 2 := by
    have h := (norm_sub_le (z a i) (v i)).trans (add_le_add (hz a i) (hv i))
    have hp := norm_nonneg (z a i - v i)
    nlinarith
  have hs : Tendsto (fun a => ∑' i, ‖z a i - v i‖ ^ 2) l (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence
      (f := fun a i => ‖z a i - v i‖ ^ 2) (g := fun _ => (0 : ℝ))
      (hc.mul_left 4)
      (fun i => by simpa using ((ht i).sub_const (v i)).norm.pow 2)
      (Eventually.of_forall (fun a i => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖z a i - v i‖)] using hd a i))
    simpa only [tsum_zero] using h
  have hnorm (a : A) : ‖z a - v‖ ^ 2 = ∑' i, ‖z a i - v i‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply] using
      lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num) (z a - v)
  have hsq : Tendsto (fun a => ‖z a - v‖ ^ 2) l (𝓝 0) := by
    simpa only [hnorm] using hs
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hroot

end Spatial.Analysis
