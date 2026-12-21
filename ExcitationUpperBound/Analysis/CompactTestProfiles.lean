import ExcitationUpperBound.Analysis.CompactSchwartzTests
import ExcitationUpperBound.Analysis.Radial.RadialTestFunctions

noncomputable section
open MeasureTheory Set
open scoped Topology ContDiff
namespace Spatial.Analysis

namespace CompactSchwartzTest

/-- Embed a real smooth compactly supported function in the canonical complex test core. -/
def ofRealFunction (f : Spatial.EuclideanSpace3 → ℝ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : CompactSchwartzTest :=
  ofFunction (fun x => (f x : ℂ)) (Complex.ofRealCLM.contDiff.comp hs)
    (hc.comp_left (g := Complex.ofReal) (by simp))

@[simp] theorem ofRealFunction_apply (f : Spatial.EuclideanSpace3 → ℝ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : Spatial.EuclideanSpace3) :
    (ofRealFunction f hs hc).val x = (f x : ℂ) := rfl

@[simp] theorem ofRealFunction_re (f : Spatial.EuclideanSpace3 → ℝ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : Spatial.EuclideanSpace3) :
    ((ofRealFunction f hs hc).val x).re = f x := rfl

@[simp] theorem ofRealFunction_im (f : Spatial.EuclideanSpace3 → ℝ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : Spatial.EuclideanSpace3) :
    ((ofRealFunction f hs hc).val x).im = 0 := rfl

theorem tsupport_ofRealFunction (f : Spatial.EuclideanSpace3 → ℝ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    tsupport (ofRealFunction f hs hc).val = tsupport f := by
  change tsupport (Complex.ofReal ∘ f) = tsupport f
  exact tsupport_comp_eq (by simp) _

end CompactSchwartzTest

/-- The fixed real radial unit-mass mollifier, in the canonical test core. -/
def compactRadialMollifier : CompactSchwartzTest :=
  CompactSchwartzTest.ofRealFunction unitRadialMollifier
    unitRadialMollifier_contDiff unitRadialMollifier_hasCompactSupport

/-- The fixed real spatial cutoff, in the canonical test core. -/
def compactSpatialCutoff : CompactSchwartzTest :=
  CompactSchwartzTest.ofRealFunction unitSpatialCutoff
    unitSpatialCutoff_contDiff unitSpatialCutoff_hasCompactSupport

@[simp] theorem compactRadialMollifier_apply (x : Spatial.EuclideanSpace3) :
    compactRadialMollifier.val x = (unitRadialMollifier x : ℂ) := rfl

@[simp] theorem compactSpatialCutoff_apply (x : Spatial.EuclideanSpace3) :
    compactSpatialCutoff.val x = (unitSpatialCutoff x : ℂ) := rfl

@[simp] theorem compactRadialMollifier_im (x : Spatial.EuclideanSpace3) :
    (compactRadialMollifier.val x).im = 0 := rfl

@[simp] theorem compactSpatialCutoff_im (x : Spatial.EuclideanSpace3) :
    (compactSpatialCutoff.val x).im = 0 := rfl

theorem compactRadialMollifier_real (x : Spatial.EuclideanSpace3) :
    ∃ r : ℝ, compactRadialMollifier.val x = (r : ℂ) :=
  ⟨unitRadialMollifier x, rfl⟩

theorem compactSpatialCutoff_real (x : Spatial.EuclideanSpace3) :
    ∃ r : ℝ, compactSpatialCutoff.val x = (r : ℂ) :=
  ⟨unitSpatialCutoff x, rfl⟩

theorem compactRadialMollifier_radial {x y : Spatial.EuclideanSpace3} (h : ‖x‖ = ‖y‖) :
    compactRadialMollifier.val x = compactRadialMollifier.val y :=
  congrArg Complex.ofReal (unitRadialMollifier_radial h)

theorem compactSpatialCutoff_radial {x y : Spatial.EuclideanSpace3} (h : ‖x‖ = ‖y‖) :
    compactSpatialCutoff.val x = compactSpatialCutoff.val y :=
  congrArg Complex.ofReal (unitSpatialCutoff_radial h)

theorem compactRadialMollifier_support : tsupport compactRadialMollifier.val ⊆
    Metric.closedBall (0 : Spatial.EuclideanSpace3) 1 := by
  unfold compactRadialMollifier
  rw [CompactSchwartzTest.tsupport_ofRealFunction]
  exact unitRadialMollifier_support

theorem compactSpatialCutoff_support : tsupport compactSpatialCutoff.val ⊆
    Metric.closedBall (0 : Spatial.EuclideanSpace3) 2 := by
  unfold compactSpatialCutoff
  rw [CompactSchwartzTest.tsupport_ofRealFunction]
  exact unitSpatialCutoff_support

theorem compactRadialMollifier_integral :
    (∫ x, compactRadialMollifier.val x ∂volume) = 1 := by
  change (∫ x, (unitRadialMollifier x : ℂ) ∂volume) = 1
  rw [integral_complex_ofReal, unitRadialMollifier_integral]
  rfl

theorem compactRadialMollifier_nonneg (x : Spatial.EuclideanSpace3) :
    0 ≤ (compactRadialMollifier.val x).re :=
  unitRadialMollifier_nonneg x

theorem compactSpatialCutoff_nonneg (x : Spatial.EuclideanSpace3) :
    0 ≤ (compactSpatialCutoff.val x).re :=
  unitSpatialCutoff_nonneg x

theorem compactSpatialCutoff_le_one (x : Spatial.EuclideanSpace3) :
    (compactSpatialCutoff.val x).re ≤ 1 :=
  unitSpatialCutoff_le_one x

theorem compactSpatialCutoff_eq_one {x : Spatial.EuclideanSpace3} (hx : ‖x‖ ≤ 1) :
    compactSpatialCutoff.val x = 1 := by
  simp only [compactSpatialCutoff_apply, unitSpatialCutoff_eq_one hx, Complex.ofReal_one]

theorem compactSpatialCutoff_eq_zero {x : Spatial.EuclideanSpace3} (hx : 2 ≤ ‖x‖) :
    compactSpatialCutoff.val x = 0 := by
  simp only [compactSpatialCutoff_apply, unitSpatialCutoff_eq_zero hx, Complex.ofReal_zero]

end Spatial.Analysis
