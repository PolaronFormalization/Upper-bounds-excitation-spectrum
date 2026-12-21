module
public import ExcitationUpperBound.Analysis.LpTranslations

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Spatial.Analysis

/-- Continuity of a single represented translation orbit. -/
lemma continuous_lpTranslation_orbit (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (fun a : Spatial.EuclideanSpace3 => lpTranslation p a u) := by
  have hpair : Continuous (fun a : Spatial.EuclideanSpace3 => (a, u)) :=
    continuous_id.prodMk continuous_const
  exact (continuous_lpTranslation p hp).comp hpair

/-- Uniform control of a single represented translation orbit near zero. -/
lemma lpTranslation_local_norm_sub_bound (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ a : Spatial.EuclideanSpace3,
      ‖a‖ ≤ η → ‖lpTranslation p a u - u‖ ≤ δ := by
  have ht := continuous_lpTranslation_orbit p hp u
  have hT : Tendsto (fun a : Spatial.EuclideanSpace3 => lpTranslation p a u)
      (𝓝 (0 : Spatial.EuclideanSpace3)) (𝓝 u) := by
    simpa only [ContinuousAt, lpTranslation_zero] using (ht.continuousAt (x := 0))
  have hn : {a : Spatial.EuclideanSpace3 | dist (lpTranslation p a u) u < δ} ∈
      𝓝 (0 : Spatial.EuclideanSpace3) := hT.eventually (Metric.ball_mem_nhds u hδ)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro a ha
  have hm : a ∈ Metric.ball (0 : Spatial.EuclideanSpace3) r := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith only [ha, hr]
  have he : dist (lpTranslation p a u) u < δ := hb hm
  exact (show ‖lpTranslation p a u - u‖ < δ from by
    simpa only [dist_eq_norm] using he).le

end Spatial.Analysis
