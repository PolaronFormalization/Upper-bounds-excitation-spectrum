import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! The finite-cover step for a set with totally bounded approximations.
The cubical application supplies the approximations by its actual finite-rank
operators. -/
open Set
namespace Metric

theorem totallyBounded_of_approximating_sets {X : Type*} [PseudoMetricSpace X]
    (s : Set X)
    (h : ∀ ε > (0 : ℝ), ∃ t : Set X, TotallyBounded t ∧
      ∀ x ∈ s, ∃ y ∈ t, dist x y < ε) : TotallyBounded s := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨t, ht, happrox⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨centers, hfinite, hcover⟩ :=
    Metric.totallyBounded_iff.mp ht (ε / 2) (half_pos hε)
  refine ⟨centers, hfinite, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := happrox x hx
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hcover hy)
  obtain ⟨hzcenter, hyz⟩ := Set.mem_iUnion.mp hz
  apply Set.mem_iUnion.mpr
  refine ⟨z, Set.mem_iUnion.mpr ⟨hzcenter, ?_⟩⟩
  apply Metric.mem_ball.mpr
  calc
    dist x z ≤ dist x y + dist y z := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hxy (Metric.mem_ball.mp hyz)
    _ = ε := add_halves ε

end Metric
