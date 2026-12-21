import ExcitationUpperBound.Analysis.CompactTestProfiles
import ExcitationUpperBound.Analysis.TestFunctionScaling

/-! The scaled fixed profiles in the canonical compact Schwartz test carrier. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- The cutoff at positive spatial scale `R`. -/
def compactScaledCutoff (R : ℝ) (hR : 0 < R) : CompactSchwartzTest :=
  CompactSchwartzTest.ofRealFunction (spatialCutoff R)
    (spatialCutoff_contDiff R) (spatialCutoff_hasCompactSupport hR)

/-- The unit-mass mollifier at positive spatial scale `ε`. -/
def compactScaledMollifier (ε : ℝ) (hε : 0 < ε) : CompactSchwartzTest :=
  CompactSchwartzTest.ofRealFunction (spatialMollifier ε)
    (spatialMollifier_contDiff ε) (spatialMollifier_hasCompactSupport hε)

@[simp] theorem compactScaledCutoff_apply (R : ℝ) (hR : 0 < R)
    (x : Spatial.EuclideanSpace3) :
    (compactScaledCutoff R hR).val x = (spatialCutoff R x : ℂ) := rfl

@[simp] theorem compactScaledMollifier_apply (ε : ℝ) (hε : 0 < ε)
    (x : Spatial.EuclideanSpace3) :
    (compactScaledMollifier ε hε).val x = (spatialMollifier ε x : ℂ) := rfl

theorem compactScaledMollifier_integral (ε : ℝ) (hε : 0 < ε) :
    (∫ x, (compactScaledMollifier ε hε).val x ∂volume) = 1 := by
  change (∫ x, (spatialMollifier ε x : ℂ) ∂volume) = 1
  rw [integral_complex_ofReal, spatialMollifier_integral hε]
  rfl

end Spatial.Analysis
