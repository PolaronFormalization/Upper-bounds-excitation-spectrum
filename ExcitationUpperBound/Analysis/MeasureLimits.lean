import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Limit interfaces from blueprint `MeasurableLimitsAndGraphs`.
These statements apply to arbitrary measures, including infinite measures.
The multiplier graph construction is supplied separately by RealMultiplier.
-/
open Filter
open scoped Topology ENNReal
namespace MeasureTheory
variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Norm convergence in L² has an almost everywhere convergent subsequence. -/
theorem exists_strictMono_tendsto_ae_of_tendsto_L2 [NormedAddCommGroup E]
    {u : ℕ → Lp E 2 μ} {v : Lp E 2 μ} (h : Tendsto u atTop (𝓝 v)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => u (σ n) x) atTop (𝓝 (v x)) :=
  (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae

/-- Two L² limits can be realized along the same strictly increasing subsequence. -/
theorem exists_strictMono_tendsto_ae_pair_of_tendsto_L2 [NormedAddCommGroup E]
    {u w : ℕ → Lp E 2 μ} {v z : Lp E 2 μ}
    (hu : Tendsto u atTop (𝓝 v)) (hw : Tendsto w atTop (𝓝 z)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ,
      Tendsto (fun n => u (σ n) x) atTop (𝓝 (v x)) ∧
      Tendsto (fun n => w (σ n) x) atTop (𝓝 (z x)) := by
  obtain ⟨σ, hσ, hσu⟩ := exists_strictMono_tendsto_ae_of_tendsto_L2 hu
  obtain ⟨τ, hτ, hτw⟩ :=
    exists_strictMono_tendsto_ae_of_tendsto_L2 (hw.comp hσ.tendsto_atTop)
  refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
  filter_upwards [hσu, hτw] with x hx hy
  exact ⟨hx.comp hτ.tendsto_atTop, hy⟩

/-- Fatou's lemma transfers a uniform extended-integral bound to a lower limit. -/
theorem lintegral_le_of_ae_le_liminf {g : X → ℝ≥0∞} {f : ℕ → X → ℝ≥0∞}
    {C : ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ)
    (hg : ∀ᵐ x ∂μ, g x ≤ liminf (fun n => f n x) atTop)
    (hC : ∀ n, ∫⁻ x, f n x ∂μ ≤ C) : ∫⁻ x, g x ∂μ ≤ C := by
  calc
    _ ≤ ∫⁻ x, liminf (fun n => f n x) atTop ∂μ := lintegral_mono_ae hg
    _ ≤ liminf (fun n => ∫⁻ x, f n x ∂μ) atTop := lintegral_liminf_le' hf
    _ ≤ C := by
      rw [liminf_eq_iSup_iInf_of_nat]
      exact iSup_le fun n => (iInf_le_of_le n (iInf_le_of_le le_rfl (hC n)))

/-- Choose a strongly measurable representative of a pointwise almost everywhere limit. -/
theorem exists_stronglyMeasurable_limit_of_ae_exists [NormedAddCommGroup E]
    {s : ℕ → X → E} (hs : ∀ n, StronglyMeasurable (s n))
    (hlim : ∀ᵐ x ∂μ, ∃ l : E, Tendsto (fun n => s n x) atTop (𝓝 l)) :
    ∃ t : X → E, StronglyMeasurable t ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => s n x) atTop (𝓝 (t x)) :=
  exists_stronglyMeasurable_limit_of_tendsto_ae (fun n => (hs n).aestronglyMeasurable) hlim

end MeasureTheory
