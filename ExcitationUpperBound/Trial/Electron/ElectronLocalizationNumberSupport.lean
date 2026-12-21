import ExcitationUpperBound.Trial.Electron.ElectronLocalizationCutoffInteractionIntegral
import StrongCoupling.Spatial.Fock.Bochner

/-! Exact preservation of finite phonon-number support under electron
localization on the original electron-phonon space. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Electron localization commutes with the actual physical finite-sector
cutoff, at every center and on every original-space state. -/
theorem electronLocalization_numberCutoff_commute (L : ℝ)
    (y : Spatial.EuclideanSpace3) (m : ℕ)
    (u : Spatial.Bosons.ElectronPhononSpace) :
    (cutoff Spatial.Bosons.Sector m).compLp (electronLocalization L y u) =
      electronLocalization L y ((cutoff Spatial.Bosons.Sector m).compLp u) := by
  apply Lp.ext
  filter_upwards [(cutoff Spatial.Bosons.Sector m).coeFn_compLp (electronLocalization L y u),
    electronLocalization_ae L y u,
    electronLocalization_ae L y ((cutoff Spatial.Bosons.Sector m).compLp u),
    (cutoff Spatial.Bosons.Sector m).coeFn_compLp u] with x hleft hu hright hbase
  rw [hleft, hright, hbase, hu]
  exact (cutoff Spatial.Bosons.Sector m).map_smul (electronLocalizationCoefficient L y x : ℂ)
    (u x)

/-- Any original state supported in sectors through m remains supported in
those same sectors after localization at every center. -/
theorem electronLocalization_numberSupport (L : ℝ)
    (y : Spatial.EuclideanSpace3) (m : ℕ)
    (u : Spatial.Bosons.ElectronPhononSpace)
    (h : (cutoff Spatial.Bosons.Sector m).compLp u = u) :
    (cutoff Spatial.Bosons.Sector m).compLp (electronLocalization L y u) =
      electronLocalization L y u := by
  rw [electronLocalization_numberCutoff_commute, h]

/-- The chosen localized free-form branch preserves the finite-sector
support for almost every center. -/
theorem electronLocalization_form_numberSupport_ae (L : ℝ) (hL : 0 < L)
    (m : ℕ) (u : Spatial.Bosons.FreeFormDomain)
    (h : (cutoff Spatial.Bosons.Sector m).compLp u.val = u.val) :
    ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (cutoff Spatial.Bosons.Sector m).compLp (electronLocalizationFormAt L y u).val =
        (electronLocalizationFormAt L y u).val := by
  filter_upwards [electronLocalizationFormAt_ae L hL u] with y hy
  rw [hy]
  exact electronLocalization_numberSupport L y m u.val h

end Spatial.Analysis
