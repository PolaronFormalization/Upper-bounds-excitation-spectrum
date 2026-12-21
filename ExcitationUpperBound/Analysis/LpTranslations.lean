module
public import ExcitationUpperBound.Analysis.CompactSchwartzTests
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Group.Measure
public import StrongCoupling.Analysis.Sobolev.Test

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Topology ENNReal ContDiff
namespace Spatial.Analysis

-- Preserve the translation convention used in the Fock-space representation.
export StrongCoupling.Analysis.Sobolev (lpTranslation lpTranslation_ae lpTranslation_zero
  lpTranslation_add lpTranslation_neg_left lpTranslation_neg_right continuous_lpTranslation)

/-- Canonical compact Schwartz tests are dense in every finite `Lᵖ`. -/
lemma CompactSchwartzTest.denseRange_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    DenseRange (CompactSchwartzTest.toLp p) := by
  apply (Lp.dense_hasCompactSupport_contDiff
    (E := Spatial.EuclideanSpace3) (F := ℂ)
    (μ := (volume : Measure Spatial.EuclideanSpace3)) hp).mono
  rintro u ⟨f, huf, hcompact, hsmooth⟩
  refine ⟨CompactSchwartzTest.ofFunction f hsmooth hcompact, ?_⟩
  apply Lp.ext
  exact (CompactSchwartzTest.toLp_ae p _).trans huf.symm

end Spatial.Analysis
