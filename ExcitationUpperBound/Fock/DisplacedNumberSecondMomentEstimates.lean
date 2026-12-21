import ExcitationUpperBound.Fock.Weyl.BochnerWeylCutoffSecondMoment
import StrongCoupling.Spatial.Fock.FiberWeyl

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem constantWeyl_amplify (f : Spatial.Bosons.OneBoson) (U : Spatial.Bosons.ElectronPhononSpace) :
    amplify volume (Spatial.Bosons.weylUnitary f).toContinuousLinearEquiv.toContinuousLinearMap U =
      fiberWeylUnitary (fun _ => f) stronglyMeasurable_const U := by
  apply Lp.ext
  filter_upwards [amplify_ae volume (Spatial.Bosons.weylUnitary f).toContinuousLinearEquiv.toContinuousLinearMap U,
    fiberWeylUnitary_ae (fun _ => f) stronglyMeasurable_const U] with x hx hy
  exact hx.trans hy.symm

/-- Blueprint DisplacedNumberSecondMoment on the original physical Hilbert
space. Both maximal number domains and their literal Weyl-displaced value are
constructed from the original hard cutoff. -/
theorem displacedNumberSecondMoment (C₀ α : ℝ) (hC : 0 < C₀) (ha : 1 ≤ α)
    (b : Spatial.Bosons.OneBoson) (U : Spatial.Bosons.ElectronPhononSpace)
    (hU : (cutoff Spatial.Bosons.Sector ⌊C₀ * α ^ 2⌋₊).compLp U = U) :
    ∃ w : Spatial.Bosons.physicalNumberOperator.domain,
      w.val = (fiberWeylUnitary (fun _ => (α : ℂ) • b) stronglyMeasurable_const).symm U ∧
      ∃ h : (Spatial.Bosons.physicalNumberPower (1 / 2)).domain, h.val = w.val ∧
        α⁻¹ ^ 4 * ‖Spatial.Bosons.physicalNumberOperator w‖ ^ 2 ≤
          displacedNumberMomentConstant C₀ b * α⁻¹ ^ 2 *
            ‖Spatial.Bosons.physicalNumberPower (1 / 2) h‖ ^ 2 := by
  obtain ⟨V, H, hV, hH, hm⟩ := bochnerDisplacedNumberSecondMoment volume C₀ α hC ha b U hU
  obtain ⟨w, hw, hwV⟩ := Spatial.Bosons.physicalNumberOperator.mem_graph_iff.mp hV
  obtain ⟨h, hh, hhH⟩ := (Spatial.Bosons.physicalNumberPower (1 / 2)).mem_graph_iff.mp hH
  refine ⟨w, ?_, h, hh.trans hw.symm, ?_⟩
  · calc
      w.val = amplify volume
          (Spatial.Bosons.weylUnitary ((α : ℂ) • b)).symm.toContinuousLinearEquiv.toContinuousLinearMap U := hw
      _ = fiberWeylUnitary (fun _ => -((α : ℂ) • b)) stronglyMeasurable_const U := by
        have he : (Spatial.Bosons.weylUnitary ((α : ℂ) • b)).symm.toContinuousLinearEquiv.toContinuousLinearMap =
            (Spatial.Bosons.weylUnitary (-((α : ℂ) • b))).toContinuousLinearEquiv.toContinuousLinearMap := by
          apply ContinuousLinearMap.ext
          intro v
          exact Spatial.Bosons.weylUnitary_symm ((α : ℂ) • b) v
        rw [he]
        exact constantWeyl_amplify _ _
      _ = _ := (fiberWeylUnitary_symm_apply (fun _ => (α : ℂ) • b) stronglyMeasurable_const U).symm
  · rw [hwV, hhH]
    exact hm

end Spatial.Analysis
