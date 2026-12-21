import ExcitationUpperBound.Trial.Electron.ElectronLocalizationRadialDomain
import StrongCoupling.Spatial.Fock.BochnerGraph

/-! Electron localization preserves the complete root-number domain and hence
the actual original free-form domain at almost every center. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Multiplication by the real electron cutoff preserves the full physical
root-number domain at each center, using the actual fiber number graph. -/
theorem electronLocalization_form_rootNumber_domain (L : ℝ)
    (y : Spatial.EuclideanSpace3) (u : Spatial.Bosons.FreeFormDomain) :
    electronLocalization L y u.val ∈ (Spatial.Bosons.physicalNumberPower (1/2 : ℝ)).domain := by
  let v : freeFormOperator.domain := u
  have hr : u.val ∈ (Spatial.Bosons.physicalNumberPower (1/2 : ℝ)).domain := by
    rw [← freeRootNumber_eq]
    exact freeForm_rootNumber_mem v
  obtain ⟨V, hV⟩ :=
    (bochnerNumberPower_domain_iff_graph
      (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2 : ℝ) u.val).mp hr
  apply (bochnerNumberPower_domain_iff_graph
    (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2 : ℝ)
    (electronLocalization L y u.val)).mpr
  refine ⟨electronLocalization L y V, ?_⟩
  filter_upwards [hV, electronLocalization_ae L y u.val,
    electronLocalization_ae L y V] with x hx hu hVx
  rw [hu, hVx]
  have hsm := (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2 : ℝ)).graph.smul_mem
    (electronLocalizationCoefficient L y x : ℂ) hx
  simpa only [Prod.smul_mk] using hsm

/-- Almost every localized original free-form state is again in the actual
free-form operator domain. -/
theorem electronLocalization_form_domain_ae (L : ℝ) (hL : 0 < L)
    (u : Spatial.Bosons.FreeFormDomain) :
    ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      electronLocalization L y u.val ∈ freeFormOperator.domain := by
  filter_upwards [electronLocalization_form_radial_domain_ae L hL u] with y hr
  rw [freeForm_domain_intersection]
  exact ⟨hr, electronLocalization_form_rootNumber_domain L y u⟩

end Spatial.Analysis
