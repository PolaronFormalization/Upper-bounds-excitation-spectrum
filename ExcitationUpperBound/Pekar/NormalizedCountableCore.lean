import ExcitationUpperBound.Pekar.Density.DensityMapBounds
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! A countable dense core of the exact normalized original H¹ constraint,
using mathlib separability of the ambient L² graph carrier. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Spatial.Analysis

def pekarNormalizedSet : Set (SobolevWeakSpace 1) :=
  {u | ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1}

theorem exists_countable_dense_pekarNormalizedSet :
    ∃ D : Set (SobolevWeakSpace 1), D.Countable ∧
      D ⊆ pekarNormalizedSet ∧ pekarNormalizedSet ⊆ closure D := by
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  haveI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  haveI : IsSeparable (volume : Measure Spatial.EuclideanSpace3) := inferInstance
  haveI : SecondCountableTopology Spatial.OnePhonon := inferInstance
  haveI : SecondCountableTopology (SobolevAmbient 1) := inferInstance
  haveI : SecondCountableTopology (SobolevWeakSpace 1) := inferInstance
  exact TopologicalSpace.exists_countable_dense_subset pekarNormalizedSet

end Spatial.Analysis
