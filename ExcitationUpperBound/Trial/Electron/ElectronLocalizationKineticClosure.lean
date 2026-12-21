import ExcitationUpperBound.Trial.Electron.ElectronLocalizationFiniteFormIMS
import ExcitationUpperBound.Analysis.MeasureLimits
import StrongCoupling.Spatial.Operators.SelfAdjointCriterion

/-! Closedness of the original momentum graph after taking an L² limit in the
localization-center variable. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

/-- A center-indexed L² limit of actual coordinate momentum graph pairs remains
in the original momentum graph at almost every center. -/
theorem electronLocalization_center_L2_graph_closed (j : Fin 3)
    {a b : ℕ → Lp Spatial.Bosons.ElectronPhononSpace 2
      (volume : Measure Spatial.EuclideanSpace3)}
    {u v : Lp Spatial.Bosons.ElectronPhononSpace 2
      (volume : Measure Spatial.EuclideanSpace3)}
    (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 v))
    (hg : ∀ n, ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (a n y, b n y) ∈
        (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph) :
    ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (u y, v y) ∈
        (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph := by
  obtain ⟨σ, hσ, hlim⟩ :=
    exists_strictMono_tendsto_ae_pair_of_tendsto_L2 ha hb
  have hgraphs : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      ∀ n, (a (σ n) y, b (σ n) y) ∈
        (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph :=
    ae_all_iff.mpr (fun n => hg (σ n))
  have hclosed := Spatial.Operators.selfadjoint_closed
    (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j)
    (momentumOperator_selfadjoint (H := Spatial.Bosons.BosonicFockSpace) j)
  filter_upwards [hlim, hgraphs] with y hy hgy
  exact hclosed.mem_of_tendsto (hy.1.prodMk_nhds hy.2)
    (Eventually.of_forall hgy)

end Spatial.Analysis
