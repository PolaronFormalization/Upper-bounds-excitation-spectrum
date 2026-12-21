import ExcitationUpperBound.Trial.Electron.ElectronLocalizationCutoffInteractionIntegral
import ExcitationUpperBound.Trial.Electron.ElectronLocalizationFreeFormIntegral

/-! Center integrability of the exact original free-form graph norm. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- At a regular localization center, the graph norm is exactly the
physical mass, radial kinetic, and complete root-number energy. -/
theorem electronLocalization_form_norm_sq_at
    (L : ℝ) (y : Spatial.EuclideanSpace3) (u : Spatial.Bosons.FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    ‖electronLocalizationFormAt L y u‖ ^ 2 =
      electronLocalizationFreeQuadratic L y u := by
  classical
  let uy : Spatial.Bosons.FreeFormDomain := electronLocalizationFormAt L y u
  have hv : uy.val = electronLocalization L y u.val := by
    change (if h : electronLocalization L y u.val ∈ freeFormOperator.domain then
      (⟨electronLocalization L y u.val, h⟩ : Spatial.Bosons.FreeFormDomain) else 0).val = _
    rw [dif_pos hy]
  have hn := freeForm_norm_identity uy
  have hr : uy.val ∈ freeMomentumModulus.domain :=
    freeForm_momentum_mem (show freeFormOperator.domain from uy)
  have hroot := electronLocalization_form_rootNumber_domain L y u
  let rootOutput : Spatial.Bosons.ElectronPhononSpace := freeRootNumber
    ⟨uy.val, freeForm_rootNumber_mem (show freeFormOperator.domain from uy)⟩
  have hrootGraph : (uy.val, rootOutput) ∈ freeRootNumber.graph :=
    (freeRootNumber).mem_graph
      ⟨uy.val, freeForm_rootNumber_mem (show freeFormOperator.domain from uy)⟩
  have hgraphEq := congrArg
    (fun T : Spatial.Bosons.ElectronPhononSpace →ₗ.[ℂ] Spatial.Bosons.ElectronPhononSpace => T.graph)
    freeRootNumber_eq
  rw [hgraphEq] at hrootGraph
  have hrootEq :
      rootOutput =
      Spatial.Bosons.physicalNumberPower (1/2 : ℝ)
        ⟨electronLocalization L y u.val, hroot⟩ := by
    exact (Spatial.Bosons.physicalNumberPower (1/2 : ℝ)).mem_graph_snd_inj
      hrootGraph ((Spatial.Bosons.physicalNumberPower (1/2 : ℝ)).mem_graph
        ⟨electronLocalization L y u.val, hroot⟩) hv
  change ‖uy‖ ^ 2 = ‖uy.val‖ ^ 2 +
    ‖freeMomentumModulus
      ⟨uy.val, freeForm_momentum_mem (show freeFormOperator.domain from uy)⟩‖ ^ 2 +
    ‖rootOutput‖ ^ 2 at hn
  rw [hrootEq] at hn
  have hr' : electronLocalization L y u.val ∈ freeMomentumModulus.domain := hv ▸ hr
  have hpinput :
      (⟨uy.val, freeForm_momentum_mem (show freeFormOperator.domain from uy)⟩ :
        freeMomentumModulus.domain) =
      ⟨electronLocalization L y u.val, hr'⟩ :=
    Subtype.ext hv
  have hnorm : ‖uy.val‖ ^ 2 = ‖electronLocalization L y u.val‖ ^ 2 :=
    congrArg (fun w : Spatial.Bosons.ElectronPhononSpace => ‖w‖ ^ 2) hv
  rw [hpinput, hnorm] at hn
  change ‖uy‖ ^ 2 =
    ‖electronLocalization L y u.val‖ ^ 2 +
      ‖freeMomentumModulus ⟨electronLocalization L y u.val, hr'⟩‖ ^ 2 +
      ‖Spatial.Bosons.physicalNumberPower (1/2 : ℝ)
        ⟨electronLocalization L y u.val, hroot⟩‖ ^ 2 at hn
  simpa only [electronLocalizationFreeQuadratic,
    electronLocalizationRadialEnergy, dif_pos hr'] using hn

/-- The localized original free-form norm squared has a finite center
integral, with the exact free quadratic energy as integrand. -/
theorem electronLocalization_form_norm_sq_integral (L : ℝ) (hL : 0 < L)
    (u : Spatial.Bosons.FreeFormDomain) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      ‖electronLocalizationFormAt L y u‖ ^ 2) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      ‖electronLocalizationFormAt L y u‖ ^ 2 ∂volume) =
      ∫ y : Spatial.EuclideanSpace3,
        electronLocalizationFreeQuadratic L y u ∂volume := by
  classical
  have hpoint :
      (fun y : Spatial.EuclideanSpace3 =>
        ‖electronLocalizationFormAt L y u‖ ^ 2) =ᵐ[volume]
      (fun y : Spatial.EuclideanSpace3 =>
        electronLocalizationFreeQuadratic L y u) := by
    filter_upwards [electronLocalization_form_domain_ae L hL u] with y hy
    exact electronLocalization_form_norm_sq_at L y u hy
  have hquad := electronLocalization_free_quadratic_integral L hL u
  exact ⟨hquad.1.congr hpoint.symm, integral_congr_ae hpoint⟩

end Spatial.Analysis
