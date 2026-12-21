import ExcitationUpperBound.Trial.Electron.ElectronLocalizationRadialIntegral

/-! Exact averaged free quadratic energy for the actual original
ElectronPhononSpace localization. Interaction and UV errors are separate. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

private def electronLocalizationOriginalRootInput (u : Spatial.Bosons.FreeFormDomain) :
    (Spatial.Bosons.physicalNumberPower (1/2 : ℝ)).domain :=
  ⟨u.val, by
    rw [← freeRootNumber_eq]
    exact freeForm_rootNumber_mem (show freeFormOperator.domain from u)⟩

/-- Complete free quadratic energy of a localized original-space vector,
using the actual radial and root-number operators. -/
def electronLocalizationFreeQuadratic (L : ℝ) (y : Spatial.EuclideanSpace3)
    (u : Spatial.Bosons.FreeFormDomain) : ℝ :=
  ‖electronLocalization L y u.val‖ ^ 2 +
    electronLocalizationRadialEnergy L y u +
    ‖Spatial.Bosons.physicalNumberPower (1/2 : ℝ)
      ⟨electronLocalization L y u.val,
        electronLocalization_form_rootNumber_domain L y u⟩‖ ^ 2

/-- Exact center-integrated free quadratic IMS. The complete root-number
term is unchanged and the sole error is the spatial kinetic cutoff term. -/
theorem electronLocalization_free_quadratic_integral (L : ℝ) (hL : 0 < L)
    (u : Spatial.Bosons.FreeFormDomain) :
    Integrable (electronLocalizationFreeQuadratic L · u) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      electronLocalizationFreeQuadratic L y u ∂volume) =
      ‖u.val‖ ^ 2 +
        ‖freeMomentumModulus
          ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 +
        ‖Spatial.Bosons.physicalNumberPower (1/2 : ℝ) (electronLocalizationOriginalRootInput u)‖ ^ 2 +
        (L⁻¹ ^ 2 * ∑ j : Fin 3,
          ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u.val‖ ^ 2 := by
  have hm := electronLocalization_mass_resolution L hL u.val
  have hr := electronLocalization_form_radial_integral L hL u
  have hn := electronLocalization_form_rootNumber_integral L hL u
    (electronLocalizationOriginalRootInput u).property
  constructor
  · exact (hm.1.add hr.1).add hn.1
  · have hfirst := integral_add (hm.1.add hr.1) hn.1
    have hsecond := integral_add hm.1 hr.1
    change (∫ y : Spatial.EuclideanSpace3,
      (‖electronLocalization L y u.val‖ ^ 2 + electronLocalizationRadialEnergy L y u) +
        ‖Spatial.Bosons.physicalNumberPower (1/2 : ℝ)
          ⟨electronLocalization L y u.val,
            electronLocalization_form_rootNumber_domain L y u⟩‖ ^ 2 ∂volume) = _
    calc
      _ = (∫ y : Spatial.EuclideanSpace3,
          ‖electronLocalization L y u.val‖ ^ 2 + electronLocalizationRadialEnergy L y u ∂volume) +
          ∫ y : Spatial.EuclideanSpace3,
            ‖Spatial.Bosons.physicalNumberPower (1/2 : ℝ)
              ⟨electronLocalization L y u.val,
                electronLocalization_form_rootNumber_domain L y u⟩‖ ^ 2 ∂volume := by
        simpa only [Pi.add_apply] using hfirst
      _ = (∫ y : Spatial.EuclideanSpace3, ‖electronLocalization L y u.val‖ ^ 2 ∂volume) +
          (∫ y : Spatial.EuclideanSpace3, electronLocalizationRadialEnergy L y u ∂volume) +
          (∫ y : Spatial.EuclideanSpace3,
            ‖Spatial.Bosons.physicalNumberPower (1/2 : ℝ)
              ⟨electronLocalization L y u.val,
                electronLocalization_form_rootNumber_domain L y u⟩‖ ^ 2 ∂volume) := by
        rw [hsecond]
      _ = _ := by
        rw [hm.2, hr.2, hn.2]
        have hroot :
            (⟨u.val, (electronLocalizationOriginalRootInput u).property⟩ :
              (Spatial.Bosons.physicalNumberPower (1/2 : ℝ)).domain) =
              electronLocalizationOriginalRootInput u := by
          apply Subtype.ext
          rfl
        rw [hroot]
        ring

end Spatial.Analysis
