import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundCrossField
import StrongCoupling.Spatial.Analysis.BoundedMultiplierCongruence

/-! The fixed normalized Pekar potential is an actual bounded L²
multiplier. This supplies the local term of the continuous full form. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

private def groundPotentialBound : ℝ :=
  Classical.choose exists_pekarUnitChoquardPotential_bound

private lemma groundPotentialBound_nonneg : 0 ≤ groundPotentialBound :=
  (Classical.choose_spec exists_pekarUnitChoquardPotential_bound).1

private lemma groundPotentialBound_pointwise (x : Spatial.EuclideanSpace3) :
    ‖pekarUnitChoquardPotential x‖ ≤ groundPotentialBound :=
  (Classical.choose_spec exists_pekarUnitChoquardPotential_bound).2 x

def positiveHalfSpaceGroundPotentialCLM : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  boundedMultiplier (E := ℂ) pekarUnitChoquardPotential
    pekarUnitChoquardPotential_continuous.measurable
    (Filter.Eventually.of_forall groundPotentialBound_pointwise)

theorem positiveHalfSpaceGroundPotentialCLM_ae (u : Spatial.OnePhonon) :
    (fun x => pekarUnitChoquardPotential x * u x) =ᵐ[volume]
      positiveHalfSpaceGroundPotentialCLM u := by
  simpa only [positiveHalfSpaceGroundPotentialCLM, smul_eq_mul] using
    (boundedMultiplier_ae (E := ℂ) pekarUnitChoquardPotential
      pekarUnitChoquardPotential_continuous.measurable
      (Filter.Eventually.of_forall groundPotentialBound_pointwise) u)

end Spatial.Analysis
