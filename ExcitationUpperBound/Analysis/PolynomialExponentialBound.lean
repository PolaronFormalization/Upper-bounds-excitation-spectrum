import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Group.Bounded
noncomputable section
open Filter
namespace Spatial.Analysis

theorem polynomial_exp_neg_uniform_bound (d : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 1 ≤ r → r^d*Real.exp (-a*r) ≤ M := by
  have ht : Tendsto (fun r : ℝ => r^d*Real.exp (-a*r)) atTop (nhds 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d : ℝ) a ha
  obtain ⟨A,hA⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  have hc : Continuous (fun r : ℝ => r^d*Real.exp (-a*r)) :=
    (continuous_id.pow d).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (1:ℝ) (max 1 A)) hc.continuousOn
  refine ⟨max 1 B,le_trans zero_le_one (le_max_left _ _),?_⟩
  intro r hr
  by_cases hAr : A ≤ r
  · exact (hA r hAr).le.trans (le_max_left _ _)
  · exact (le_abs_self _).trans ((hB r ⟨hr,(le_of_not_ge hAr).trans (le_max_right _ _)⟩).trans (le_max_right _ _))

end Spatial.Analysis
