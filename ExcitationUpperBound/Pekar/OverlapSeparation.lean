import ExcitationUpperBound.Pekar.OverlapHilbertIdentity
import ExcitationUpperBound.Pekar.OverlapDecay
import Mathlib.Topology.Order.Compact
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Spatial.Analysis

/-- Strict overlap loss away from zero, before choosing the polynomial
parameter. The constant is uniform over the entire unbounded exterior. -/
theorem pekarTranslatedOverlap_reference_separated (r : ℝ) (hr : 0 < r) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ q : Spatial.EuclideanSpace3, r ≤ ‖q‖ →
      2*γ ≤ pekarFieldFourthMoment-pekarTranslatedOverlap (fieldDensityMeasure pekarChosenField) q := by
  let S := pekarTranslatedOverlap (fieldDensityMeasure pekarChosenField)
  let a := pekarFieldFourthMoment
  have ha : 0 < a := pekarFieldFourthMoment_pos
  have hc : Continuous (fun q => a-S q) := continuous_const.sub (pekarTranslatedOverlap_continuous _)
  have htail : ∀ᶠ q in cocompact Spatial.EuclideanSpace3, S q < a/2 :=
    pekarTranslatedOverlap_reference_tendsto_zero.eventually (Iio_mem_nhds (half_pos ha))
  obtain ⟨R,hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact htail (0 : Spatial.EuclideanSpace3)
  let K : Set Spatial.EuclideanSpace3 := Metric.closedBall 0 R ∩ {q | r ≤ ‖q‖}
  have hK : IsCompact K := (isCompact_closedBall (0 : Spatial.EuclideanSpace3) R).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hpos (q : Spatial.EuclideanSpace3) (hq : r ≤ ‖q‖) : 0 < a-S q := by
    have hle := pekarTranslatedOverlap_reference_le q
    by_contra! hn
    have he : S q=a := by linarith only [hle,hn]
    have hz := pekarTranslatedOverlap_reference_maximum_unique q he
    rw [hz,norm_zero] at hq
    exact (not_le_of_gt hr) hq
  by_cases hne : K.Nonempty
  · obtain ⟨q₀,hq₀,hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
    have hm : 0 < a-S q₀ := hpos q₀ hq₀.2
    let γ := (1/2)*min (a/2) (a-S q₀)
    refine ⟨γ,by dsimp only [γ]; positivity,?_⟩
    intro q hq
    change 2*γ ≤ a-S q
    have he : 2*γ=min (a/2) (a-S q₀) := by dsimp only [γ]; ring
    rw [he]
    by_cases hball : q ∈ Metric.closedBall (0 : Spatial.EuclideanSpace3) R
    · exact (min_le_right _ _).trans (hmin ⟨hball,hq⟩)
    · have ht : S q < a/2 := hR hball
      exact (min_le_left _ _).trans (by linarith only [ht])
  · refine ⟨a/4,by positivity,?_⟩
    intro q hq
    have hball : q ∉ Metric.closedBall (0 : Spatial.EuclideanSpace3) R := by
      intro hb
      exact hne ⟨q,hb,hq⟩
    have ht : S q < a/2 := hR hball
    change 2*(a/4) ≤ a-S q
    linarith only [ht]

end Spatial.Analysis
