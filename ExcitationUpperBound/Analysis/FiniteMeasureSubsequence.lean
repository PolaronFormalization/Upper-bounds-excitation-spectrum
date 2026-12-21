import ExcitationUpperBound.Analysis.MeasureLimits

/-!
# A common almost-everywhere convergent subsequence for finitely many L² limits

The finite-family assertion in blueprint `lem:v51-lib-limits`, part 1
(`MeasurableLimitsAndGraphs`). The underlying measure is arbitrary.
-/

open Filter
open scoped Topology

namespace MeasureTheory

variable {X E ι : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E]

/-- Finitely many L²-convergent sequences have a common strictly increasing
subsequence along which all their canonical representatives converge almost
everywhere. No finite-measure assumption is needed. -/
theorem exists_strictMono_tendsto_ae_finset_of_tendsto_L2
    {u : ι → ℕ → Lp E 2 μ} {v : ι → Lp E 2 μ} (s : Finset ι)
    (h : ∀ i ∈ s, Tendsto (u i) atTop (𝓝 (v i))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂μ, ∀ i ∈ s,
        Tendsto (fun n => u i (σ n) x) atTop (𝓝 (v i x)) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro _
      refine ⟨id, strictMono_id, ?_⟩
      exact Filter.Eventually.of_forall (by simp)
  | @insert i s hi ih =>
      intro h
      obtain ⟨σ, hσ, hσu⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      obtain ⟨τ, hτ, hτu⟩ := exists_strictMono_tendsto_ae_of_tendsto_L2
        ((h i (Finset.mem_insert_self i s)).comp hσ.tendsto_atTop)
      refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
      filter_upwards [hσu, hτu] with x hx hy
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hy
      · exact (hx j hj).comp hτ.tendsto_atTop

/-- The finite-indexed version of the common subsequence theorem. -/
theorem exists_strictMono_tendsto_ae_finite_of_tendsto_L2 [Finite ι]
    {u : ι → ℕ → Lp E 2 μ} {v : ι → Lp E 2 μ}
    (h : ∀ i, Tendsto (u i) atTop (𝓝 (v i))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂μ, ∀ i,
        Tendsto (fun n => u i (σ n) x) atTop (𝓝 (v i x)) := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨σ, hσ, hσu⟩ :=
    exists_strictMono_tendsto_ae_finset_of_tendsto_L2 (Finset.univ : Finset ι)
      (fun i _ => h i)
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hσu] with x hx
  exact fun i => hx i (Finset.mem_univ i)

end MeasureTheory
