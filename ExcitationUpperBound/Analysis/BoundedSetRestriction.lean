import ExcitationUpperBound.Analysis.Gaussian.CubicalRestriction
import Mathlib.Topology.MetricSpace.Bounded

/-! Restriction estimates on arbitrary bounded sets, using actual restricted L²
classes and a containing cube. No regularity of the set boundary is needed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Spatial.Analysis

theorem boundedSet_subset_cubicalOuterCube {s : Set Spatial.EuclideanSpace3}
    (hs : Bornology.IsBounded s) :
    ∃ a b : ℝ, a < b ∧ s ⊆ cubicalOuterCube a b := by
  obtain ⟨R, hR, hsR⟩ := hs.subset_ball_lt 0 0
  refine ⟨-R, R, by linarith, ?_⟩
  intro x hx j
  have hxR : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hsR hx
  have hcoord : |x j| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x j)
  have hj : |x j| < R := hcoord.trans_lt hxR
  exact ⟨(abs_lt.mp hj).1.le, (abs_lt.mp hj).2⟩

theorem norm_restriction_mono (s t : Set Spatial.EuclideanSpace3)
    (hst : s ⊆ t) (u : Spatial.OnePhonon) :
    ‖LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 s u‖ ≤
      ‖LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 t u‖ := by
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn ℂ s u),
    eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn ℂ t u)]
  exact ENNReal.toReal_mono ((Lp.memLp u).restrict t).eLpNorm_ne_top
    (eLpNorm_mono_measure u (Measure.restrict_mono hst le_rfl))

theorem tendsto_restriction_of_tendsto_cubicalRestrictions
    {u : ℕ → Spatial.OnePhonon} {v : Spatial.OnePhonon}
    (h : ∀ a b : ℝ, a < b → Tendsto
      (fun n => cubicalRestriction a b (u n)) atTop (𝓝 (cubicalRestriction a b v)))
    {s : Set Spatial.EuclideanSpace3} (hs : Bornology.IsBounded s) :
    Tendsto (fun n => LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 s (u n))
      atTop (𝓝 (LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 s v)) := by
  obtain ⟨a, b, hab, hsub⟩ := boundedSet_subset_cubicalOuterCube hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc := (tendsto_iff_norm_sub_tendsto_zero.mp (h a b hab))
  apply squeeze_zero (fun n => norm_nonneg _) _ hc
  intro n
  simpa only [← map_sub, cubicalRestriction] using
    norm_restriction_mono s (cubicalOuterCube a b) hsub (u n - v)

end Spatial.Analysis
