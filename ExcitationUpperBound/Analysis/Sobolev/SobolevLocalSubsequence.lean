import ExcitationUpperBound.Analysis.Gaussian.CubicalCompactness
import ExcitationUpperBound.Analysis.Sobolev.SobolevWeakSubsequence
import ExcitationUpperBound.Analysis.WeakHilbertMaps
import ExcitationUpperBound.Analysis.BoundedSetRestriction

/-! One actual H¹ weak subsequence converges strongly after restriction to every
cube. Concrete finite cubical averages supply precompactness; bounded Hilbert
maps identify each possible local cluster point with the same weak limit. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace Spatial.Analysis

/-- Weak H¹ convergence and boundedness imply strong convergence on each actual cube. -/
theorem sobolev_cubicalRestriction_tendsto_of_weak
    (u : ℕ → SobolevWeakSpace 1) (g : SobolevWeakSpace 1) {B : ℝ}
    (hB : ∀ n, ‖u n‖ ≤ B)
    (hweak : ∀ y : SobolevWeakSpace 1,
      Tendsto (fun n => ⟪u n, y⟫_ℂ) atTop (𝓝 ⟪g, y⟫_ℂ))
    (a b : ℝ) (hab : a < b) :
    Tendsto (fun n => cubicalRestriction a b ((u n).val (SobolevMultiIndex.zero 1)))
      atTop (𝓝 (cubicalRestriction a b (g.val (SobolevMultiIndex.zero 1)))) := by
  have hBpos : 0 ≤ B := (norm_nonneg (u 0)).trans (hB 0)
  let L := (cubicalRestriction a b).comp (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1))
  have hpre : TotallyBounded (range (fun n => L (u n))) := by
    apply TotallyBounded.subset ?_
      (totallyBounded_cubicalRestriction_sobolevBall a b B hab hBpos)
    rintro _ ⟨n, rfl⟩
    refine ⟨u n, ?_, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hB n
  exact L.tendsto_of_inner_tendsto_of_totallyBounded hweak hpre

/-- A single actual weak H¹ subsequence has componentwise weak convergence and
strong zeroth-coordinate convergence on every cube, retaining its norm bounds. -/
theorem SobolevWeakSpace.exists_weak_localSubsequence
    (u : ℕ → SobolevWeakSpace 1) {B : ℝ} (hB : ∀ n, ‖u n‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : SobolevWeakSpace 1, ‖g‖ ≤ B ∧
      (∀ y : SobolevWeakSpace 1,
        Tendsto (fun n => ⟪u (σ n), y⟫_ℂ) atTop (𝓝 ⟪g, y⟫_ℂ)) ∧
      ‖g‖ ≤ liminf (fun n => ‖u (σ n)‖) atTop ∧
      (∀ β : SobolevMultiIndex 1, ∀ v : Spatial.OnePhonon,
        Tendsto (fun n => ⟪(u (σ n)).val β, v⟫_ℂ) atTop (𝓝 ⟪g.val β, v⟫_ℂ)) ∧
      (∀ a b : ℝ, a < b →
        Tendsto (fun n => cubicalRestriction a b ((u (σ n)).val (SobolevMultiIndex.zero 1)))
          atTop (𝓝 (cubicalRestriction a b (g.val (SobolevMultiIndex.zero 1))))) := by
  obtain ⟨σ, hσ, g, hg, hweak, hliminf⟩ := SobolevWeakSpace.exists_weakSubsequence 1 u hB
  refine ⟨σ, hσ, g, hg, hweak, hliminf, ?_, ?_⟩
  · intro β v
    exact (sobolevCoordinateCLM 1 β).inner_tendsto_map hweak v
  · intro a b hab
    exact sobolev_cubicalRestriction_tendsto_of_weak (fun n => u (σ n)) g
      (fun n => hB (σ n)) hweak a b hab

/-- The same weak subsequence converges strongly on every bounded set, with no
boundary regularity or extra measurable-set assumption on that set. -/
theorem SobolevWeakSpace.exists_weak_boundedSetSubsequence
    (u : ℕ → SobolevWeakSpace 1) {B : ℝ} (hB : ∀ n, ‖u n‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : SobolevWeakSpace 1, ‖g‖ ≤ B ∧
      (∀ y : SobolevWeakSpace 1,
        Tendsto (fun n => ⟪u (σ n), y⟫_ℂ) atTop (𝓝 ⟪g, y⟫_ℂ)) ∧
      ‖g‖ ≤ liminf (fun n => ‖u (σ n)‖) atTop ∧
      (∀ β : SobolevMultiIndex 1, ∀ v : Spatial.OnePhonon,
        Tendsto (fun n => ⟪(u (σ n)).val β, v⟫_ℂ) atTop (𝓝 ⟪g.val β, v⟫_ℂ)) ∧
      (∀ s : Set Spatial.EuclideanSpace3, Bornology.IsBounded s →
        Tendsto (fun n => LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 s
          ((u (σ n)).val (SobolevMultiIndex.zero 1))) atTop
          (𝓝 (LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2 s
            (g.val (SobolevMultiIndex.zero 1))))) := by
  obtain ⟨σ, hσ, g, hg, hweak, hliminf, hcoord, hlocal⟩ :=
    SobolevWeakSpace.exists_weak_localSubsequence u hB
  refine ⟨σ, hσ, g, hg, hweak, hliminf, hcoord, ?_⟩
  intro s hs
  exact tendsto_restriction_of_tendsto_cubicalRestrictions hlocal hs

end Spatial.Analysis
