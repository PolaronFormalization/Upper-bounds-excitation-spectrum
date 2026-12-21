import ExcitationUpperBound.Fock.DisplacedNumberSecondMomentEstimates
import ExcitationUpperBound.Fiber.PhysicalBoundedDensityWeyl
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The source second moment for an already specified actual displaced state.
The moment is DERIVED from the original Weyl image's same hard cutoff. -/
theorem displacedStateNumberSecondMoment (C₀ α : ℝ) (hC : 0 < C₀) (ha : 1 ≤ α)
    (φ : Spatial.Bosons.OneBoson) (U : Spatial.Bosons.physicalNumberOperator.domain)
    (hcut : (cutoff Spatial.Bosons.Sector ⌊C₀ * α ^ 2⌋₊).compLp (constantWeylNumberInput ((α : ℂ) • φ) U).val =
      (constantWeylNumberInput ((α : ℂ) • φ) U).val) :
    α⁻¹ ^ 4 * ‖Spatial.Bosons.physicalNumberOperator U‖ ^ 2 ≤
      displacedNumberMomentConstant C₀ φ * α⁻¹ ^ 2 *
        ‖Spatial.Bosons.physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2 := by
  let V := constantWeylNumberInput ((α : ℂ) • φ) U
  let W := fiberWeylUnitary (fun _ => (α : ℂ) • φ) stronglyMeasurable_const
  obtain ⟨w, hw, h, hh, hm⟩ := displacedNumberSecondMoment C₀ α hC ha φ V.val hcut
  have hV : V.val = W U.val := rfl
  rw [hV, LinearIsometryEquiv.symm_apply_apply] at hw
  have hn : Spatial.Bosons.physicalNumberOperator w = Spatial.Bosons.physicalNumberOperator U :=
    Spatial.Bosons.physicalNumberOperator.mem_graph_snd_inj (Spatial.Bosons.physicalNumberOperator.mem_graph w)
      (Spatial.Bosons.physicalNumberOperator.mem_graph U) hw
  have hv : h.val = (fiberPhysicalNumberRootInput U).val :=
    hh.trans (hw.trans (fiberPhysicalNumberRootInput_value U).symm)
  have hhN : Spatial.Bosons.physicalNumberPower (1 / 2) h = Spatial.Bosons.physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U) :=
    (Spatial.Bosons.physicalNumberPower (1 / 2)).mem_graph_snd_inj ((Spatial.Bosons.physicalNumberPower (1 / 2)).mem_graph h)
      ((Spatial.Bosons.physicalNumberPower (1 / 2)).mem_graph (fiberPhysicalNumberRootInput U)) hv
  rw [hn, hhN] at hm
  exact hm

end Spatial.Analysis
