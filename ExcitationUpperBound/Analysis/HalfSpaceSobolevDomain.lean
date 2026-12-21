import ExcitationUpperBound.Analysis.Sobolev.SobolevMollification
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneIndices
import ExcitationUpperBound.Analysis.HalfSpaceReflection
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! The zero-boundary half-space domain uses actual restricted-measure L²
coordinates and the closure of the genuine compact smooth core. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

/-- The open half-space through the origin, with its actual restricted measure. -/
abbrev positiveNormalHalfSpace (n : Spatial.EuclideanSpace3) : Set Spatial.EuclideanSpace3 :=
  affinePositiveHalfSpace n 0

abbrev HalfSpaceSobolevAmbient (n : Spatial.EuclideanSpace3) :=
  PiLp 2 (fun _ : SobolevMultiIndex 1 =>
    Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).restrict (positiveNormalHalfSpace n)))

/-- Restrict all four original weak coordinates, in their original order. -/
def halfSpaceSobolevRestriction (n : Spatial.EuclideanSpace3) :
    SobolevWeakSpace 1 →L[ℂ] HalfSpaceSobolevAmbient n :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun β =>
      (LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2
        (positiveNormalHalfSpace n)).comp (sobolevCoordinateCLM 1 β)))

@[simp] lemma halfSpaceSobolevRestriction_apply (n : Spatial.EuclideanSpace3)
    (g : SobolevWeakSpace 1) (β : SobolevMultiIndex 1) :
    halfSpaceSobolevRestriction n g β =
      LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2
        (positiveNormalHalfSpace n) (g.val β) := rfl

/-- Actual full-space compact tests supported strictly inside the open half-space. -/
abbrev HalfSpaceCompactTest (n : Spatial.EuclideanSpace3) :=
  {φ : CompactSchwartzTest // tsupport φ.val ⊆ positiveNormalHalfSpace n}

/-- The represented compact core in the norm consisting of the value and
three first weak derivatives, all integrated on the half-space. -/
def halfSpaceCompactCore (n : Spatial.EuclideanSpace3) : Submodule ℂ (HalfSpaceSobolevAmbient n) :=
  Submodule.span ℂ (Set.range (fun φ : HalfSpaceCompactTest n =>
    halfSpaceSobolevRestriction n (compactTestToSobolev 1 φ.val)))

/-- H¹₀(H), as the closure of its actual represented compact smooth core. -/
def halfSpaceZeroBoundaryGraph (n : Spatial.EuclideanSpace3) :
    Submodule ℂ (HalfSpaceSobolevAmbient n) :=
  (halfSpaceCompactCore n).topologicalClosure

abbrev HalfSpaceZeroBoundarySpace (n : Spatial.EuclideanSpace3) :=
  ↥(halfSpaceZeroBoundaryGraph n)

instance (n : Spatial.EuclideanSpace3) : CompleteSpace (HalfSpaceZeroBoundarySpace n) :=
  (halfSpaceCompactCore n).isClosed_topologicalClosure.completeSpace_coe

lemma halfSpaceCompactTest_mem_zeroBoundaryGraph (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) :
    halfSpaceSobolevRestriction n (compactTestToSobolev 1 φ.val) ∈
      halfSpaceZeroBoundaryGraph n :=
  (halfSpaceCompactCore n).le_topologicalClosure
    (Submodule.subset_span ⟨φ, rfl⟩)

lemma halfSpaceSobolevAmbient_norm_sq (n : Spatial.EuclideanSpace3)
    (v : HalfSpaceSobolevAmbient n) :
    ‖v‖ ^ 2 = ‖v (SobolevMultiIndex.zero 1)‖ ^ 2 +
      ∑ j : Fin 3, ‖v (sobolevFirstIndex j)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, sum_sobolevOrderOneIndex]

end Spatial.Analysis
