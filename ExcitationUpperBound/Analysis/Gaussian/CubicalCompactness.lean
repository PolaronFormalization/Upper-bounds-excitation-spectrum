import ExcitationUpperBound.Analysis.Gaussian.CubicalRestriction
import ExcitationUpperBound.Analysis.MetricApproximation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Concrete total boundedness of the restriction of an H¹ ball. The compact
approximating sets are closed balls in the actual finite-dimensional restricted
averaging subspaces, mapped into the original restricted L² space. -/
noncomputable section
open MeasureTheory Set Metric
namespace Spatial.Analysis

/-- Local restriction of a bounded actual H¹ ball is totally bounded. -/
theorem totallyBounded_cubicalRestriction_sobolevBall (a b B : ℝ)
    (hab : a < b) (hB : 0 ≤ B) :
    TotallyBounded ((fun g : SobolevWeakSpace 1 =>
      cubicalRestriction a b (g.val (SobolevMultiIndex.zero 1))) ''
        Metric.closedBall (0 : SobolevWeakSpace 1) B) := by
  classical
  apply Metric.totallyBounded_of_approximating_sets
  intro ε hε
  obtain ⟨N, hlarge⟩ := exists_nat_gt (2 * (b - a) * B / ε)
  have hNR : 0 < (N : ℝ) := lt_of_le_of_lt
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_pos.mpr hab).le) hB) hε.le) hlarge
  have hN : 0 < N := Nat.cast_pos.mp hNR
  have hmesh := cubicalMesh_pos a b N hab hN
  have hfine : 2 * cubicalMesh a b N * B < ε := by
    have hn := (div_lt_iff₀ hε).mp hlarge
    calc
      _ = (2 * (b - a) * B) / (N : ℝ) := by unfold cubicalMesh; ring
      _ < ε := (div_lt_iff₀ hNR).mpr (by nlinarith [hn])
  let S := cubicalRestrictedAverageSpan a b N hab hN
  letI : FiniteDimensional ℂ S := finiteDimensional_cubicalRestrictedAverageSpan a b N hab hN
  letI : ProperSpace S := FiniteDimensional.proper ℂ S
  let K := (fun z : S => (z : Lp ℂ 2
    ((volume : Measure Spatial.EuclideanSpace3).restrict (cubicalOuterCube a b)))) ''
      Metric.closedBall (0 : S) B
  have hK : IsCompact K := (isCompact_closedBall (0 : S) B).image continuous_subtype_val
  refine ⟨K, hK.totallyBounded, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have hgn : ‖g‖ ≤ B := by simpa only [Metric.mem_closedBall, dist_zero_right] using hg
  let u := g.val (SobolevMultiIndex.zero 1)
  let v := cubicalAverages a b N hab hN u
  have hu : ‖u‖ ≤ ‖g‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hn := sobolevOrderOne_norm_sq g
    change ‖g.val (SobolevMultiIndex.zero 1)‖^2 ≤ ‖g‖^2
    linarith [sq_nonneg (sobolevGradientNorm g)]
  have hv : ‖cubicalRestriction a b v‖ ≤ B :=
    (cubicalRestriction_norm_le a b v).trans
      ((cubicalAverages_norm_le a b N hab hN u).trans (hu.trans hgn))
  have hmem : cubicalRestriction a b v ∈ S :=
    cubicalRestriction_averages_mem_span a b N hab hN u
  refine ⟨cubicalRestriction a b v, ?_, ?_⟩
  · refine ⟨⟨cubicalRestriction a b v, hmem⟩, ?_, rfl⟩
    change dist (⟨cubicalRestriction a b v, hmem⟩ : S) 0 ≤ B
    rw [dist_zero_right]
    change ‖cubicalRestriction a b v‖ ≤ B
    exact hv
  · have herr : ‖cubicalRestriction a b (u - v)‖ ≤
        2 * cubicalMesh a b N * ‖g‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
        (mul_nonneg (by norm_num) hmesh.le) (norm_nonneg _))).mp
      have hs := cubicalRestriction_approximation_sq g a b N hab hN
      change ‖cubicalRestriction a b (u - v)‖^2 ≤ _ at hs
      nlinarith [sq_nonneg (cubicalMesh a b N * ‖g‖)]
    rw [dist_eq_norm, ← map_sub]
    exact (herr.trans (mul_le_mul_of_nonneg_left hgn
      (mul_nonneg (by norm_num) hmesh.le))).trans_lt hfine

end Spatial.Analysis
