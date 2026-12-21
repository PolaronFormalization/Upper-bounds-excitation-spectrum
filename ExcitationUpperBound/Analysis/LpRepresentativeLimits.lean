import ExcitationUpperBound.Analysis.FiniteMeasureSubsequence

/-! The subsequence conclusions for arbitrary representatives of the given
L² classes. Countable null-set intersections transfer the canonical result.
-/
open Filter
open scoped Topology
namespace MeasureTheory
variable {X E ι : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]

/-- A finite family of L²-convergent sequences has one common pointwise a.e.
subsequence for any specified representatives of the sequence and limit classes. -/
theorem exists_strictMono_tendsto_ae_finite_representatives [Finite ι]
    {u : ι → ℕ → Lp E 2 μ} {v : ι → Lp E 2 μ}
    {f : ι → ℕ → X → E} {g : ι → X → E}
    (h : ∀ i, Tendsto (u i) atTop (𝓝 (v i)))
    (hf : ∀ i n, f i n =ᵐ[μ] (u i n : X → E))
    (hg : ∀ i, g i =ᵐ[μ] (v i : X → E)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ, ∀ i,
      Tendsto (fun n => f i (σ n) x) atTop (𝓝 (g i x)) := by
  obtain ⟨σ, hσ, hs⟩ := exists_strictMono_tendsto_ae_finite_of_tendsto_L2 h
  have hf' : ∀ᵐ x ∂μ, ∀ i n, f i n x = u i n x :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hf i))
  have hg' : ∀ᵐ x ∂μ, ∀ i, g i x = v i x := ae_all_iff.mpr hg
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hs, hf', hg'] with x hx hfx hgx
  intro i
  have he : (fun n => f i (σ n) x) = (fun n => u i (σ n) x) :=
    funext (fun n => hfx i (σ n))
  rw [he, hgx i]
  exact hx i

/-- The one-sequence representative version follows from the finite-family result. -/
theorem exists_strictMono_tendsto_ae_representatives
    {u : ℕ → Lp E 2 μ} {v : Lp E 2 μ} {f : ℕ → X → E} {g : X → E}
    (h : Tendsto u atTop (𝓝 v)) (hf : ∀ n, f n =ᵐ[μ] (u n : X → E))
    (hg : g =ᵐ[μ] (v : X → E)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => f (σ n) x) atTop (𝓝 (g x)) := by
  obtain ⟨σ, hσ, hs⟩ := exists_strictMono_tendsto_ae_finite_representatives
    (ι := Unit) (u := fun _ => u) (v := fun _ => v)
    (f := fun _ => f) (g := fun _ => g) (fun _ => h) (fun _ => hf) (fun _ => hg)
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hs] with x hx
  exact hx ()

end MeasureTheory
