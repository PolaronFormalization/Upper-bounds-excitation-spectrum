import ExcitationUpperBound.Analysis.LpTranslations
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Homeomorph.Lemmas
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

private theorem euclideanCocompact_isCountablyGenerated :
    (cocompact Spatial.EuclideanSpace3).IsCountablyGenerated := by
  rw [←(Metric.cobounded_eq_cocompact (α := Spatial.EuclideanSpace3)),
    ←(comap_norm_atTop (E := Spatial.EuclideanSpace3))]
  infer_instance

/-- Translated integration of an actual bounded continuous function vanishing
at infinity, against an arbitrary finite measure. -/
theorem finiteMeasure_translation_integral_tendsto_zero
    (f : Spatial.EuclideanSpace3 → ℝ) (hf : Continuous f) (B : ℝ)
    (hB : ∀ y, ‖f y‖ ≤ B) (hf0 : Tendsto f (cocompact Spatial.EuclideanSpace3) (𝓝 0))
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] :
    Tendsto (fun q : Spatial.EuclideanSpace3 => ∫ y, f (y+q) ∂ν)
      (cocompact Spatial.EuclideanSpace3) (𝓝 0) := by
  haveI := euclideanCocompact_isCountablyGenerated
  have hm (q : Spatial.EuclideanSpace3) : AEStronglyMeasurable (fun y => f (y+q)) ν :=
    (hf.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hb (q : Spatial.EuclideanSpace3) : ∀ᵐ y ∂ν, ‖f (y+q)‖ ≤ B := ae_of_all ν (fun y => hB (y+q))
  have ht : ∀ᵐ y ∂ν, Tendsto (fun q : Spatial.EuclideanSpace3 => f (y+q))
      (cocompact Spatial.EuclideanSpace3) (𝓝 0) := by
    filter_upwards [] with y
    have hy : Tendsto (fun q : Spatial.EuclideanSpace3 => y+q)
        (cocompact Spatial.EuclideanSpace3) (cocompact Spatial.EuclideanSpace3) := by
      change map (Homeomorph.addLeft y) (cocompact Spatial.EuclideanSpace3) ≤ cocompact Spatial.EuclideanSpace3
      rw [(Homeomorph.addLeft y).map_cocompact]
    exact hf0.comp hy
  have h := tendsto_integral_filter_of_dominated_convergence (μ := ν)
    (l := cocompact Spatial.EuclideanSpace3) (fun _ : Spatial.EuclideanSpace3 => B)
    (Eventually.of_forall hm) (Eventually.of_forall hb) (integrable_const (μ := ν) B) ht
  simpa only [integral_zero] using h

end Spatial.Analysis
