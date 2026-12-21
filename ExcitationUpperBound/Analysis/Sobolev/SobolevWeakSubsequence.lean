import ExcitationUpperBound.Analysis.Sobolev.SobolevWeakGraph
import ExcitationUpperBound.Analysis.HilbertWeakSubsequence

/-! The general verified Hilbert subsequence theorem on the actual Sobolev graph carriers. -/
open Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis

/-- Bounded complex weak Sobolev sequences have weakly convergent subsequences. -/
theorem SobolevWeakSpace.exists_weakSubsequence (m : ℕ)
    (u : ℕ → SobolevWeakSpace m) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ x : SobolevWeakSpace m, ‖x‖ ≤ C ∧
      (∀ y : SobolevWeakSpace m,
        Tendsto (fun n => ⟪u (σ n), y⟫_ℂ) atTop (𝓝 ⟪x, y⟫_ℂ)) ∧
      ‖x‖ ≤ liminf (fun n => ‖u (σ n)‖) atTop :=
  InnerProductSpace.exists_strictMono_inner_tendsto_of_bounded (𝕜 := ℂ) u hC

/-- The same theorem on the closed real fixed-conjugation graph. -/
theorem SobolevRealWeakSpace.exists_weakSubsequence (m : ℕ)
    (u : ℕ → SobolevRealWeakSpace m) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ x : SobolevRealWeakSpace m, ‖x‖ ≤ C ∧
      (∀ y : SobolevRealWeakSpace m,
        Tendsto (fun n => ⟪u (σ n), y⟫_ℝ) atTop (𝓝 ⟪x, y⟫_ℝ)) ∧
      ‖x‖ ≤ liminf (fun n => ‖u (σ n)‖) atTop :=
  InnerProductSpace.exists_strictMono_inner_tendsto_of_bounded (𝕜 := ℝ) u hC

end Spatial.Analysis
