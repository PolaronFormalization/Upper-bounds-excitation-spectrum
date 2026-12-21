import ExcitationUpperBound.Fiber.OriginalConfigurationLaw
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- A concrete configuration event/function is measurable exactly sectorwise. -/
theorem originalConfiguration_measurable {Z : Type*} [MeasurableSpace Z]
    (f : OriginalConfiguration → Z) (hf : ∀ n, Measurable (fun Y : Spatial.Bosons.Coordinates n => f ⟨n,Y⟩)) :
    Measurable f := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  exact hf n hs

theorem originalConfigurationMeasure_ae_cutoff (u : Spatial.Bosons.ElectronPhononSpace) (N : ℕ)
    (hu : (cutoff Spatial.Bosons.Sector N).compLp u = u) :
    ∀ᵐ c ∂originalConfigurationMeasure u, c.1 ≤ N := by
  rw [ae_iff]
  simpa only [not_le] using originalConfigurationMeasure_cutoff u N hu

theorem originalConfigurationMeasure_integrable (u : Spatial.Bosons.ElectronPhononSpace)
    (f : OriginalConfiguration → ℝ) (hf : Measurable f) (A : ℝ) (hbound : ∀ c, |f c| ≤ A) :
    Integrable f (originalConfigurationMeasure u) := by
  apply (integrable_const A).mono' hf.aestronglyMeasurable
  exact ae_of_all _ (fun c => by simpa only [Real.norm_eq_abs] using hbound c)

/-- Exact integral against the DERIVED original Born law. This is the density
formula; the physical multiplier expectation bridge is proved separately. -/
theorem originalConfigurationMeasure_integral (u : Spatial.Bosons.ElectronPhononSpace)
    (f : OriginalConfiguration → ℝ) (hf : Measurable f) (A : ℝ) (hbound : ∀ c, |f c| ≤ A) :
    (∫ c, f c ∂originalConfigurationMeasure u) =
      ∑' n, ∫ Y : Spatial.Bosons.Coordinates n, ‖originalConfigurationKernel u n Y‖^2*f ⟨n,Y⟩ ∂sectorMeasure n := by
  have hi := originalConfigurationMeasure_integrable u f hf A hbound
  calc
    _ = ∑' n, ∫ c, f c ∂Measure.map (Sigma.mk n : Spatial.Bosons.Coordinates n → OriginalConfiguration)
        (originalConfigurationSectorMeasure u n) := integral_sum_measure hi
    _ = _ := tsum_congr (fun n => by
      rw [integral_map (originalConfiguration_sigmaMk_measurable n).aemeasurable hf.aestronglyMeasurable]
      exact integral_l2DensityMeasure (sectorMeasure n) (originalConfigurationKernel u n) (fun Y => f ⟨n,Y⟩))

end Spatial.Analysis
