import ExcitationUpperBound.Trial.Electron.ElectronLocalizationCenterMassL2

/-! Complex inner-product resolution for original electron localization. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- The center-indexed localization map on the original electron-phonon
space is a complex linear isometry. -/
def electronLocalizationCenterIsometry (L : ℝ) (hL : 0 < L) :
    Spatial.Bosons.ElectronPhononSpace →ₗᵢ[ℂ]
      Lp Spatial.Bosons.ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3) :=
  { toFun := electronLocalizationCenterMass L hL
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [electronLocalizationCenterMass_ae L hL (u+v),
        electronLocalizationCenterMass_ae L hL u,
        electronLocalizationCenterMass_ae L hL v,
        Lp.coeFn_add (electronLocalizationCenterMass L hL u)
          (electronLocalizationCenterMass L hL v)] with y hsum hu hv hadd
      rw [hsum, hadd, Pi.add_apply, hu, hv]
      exact (electronLocalization L y).map_add u v
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [electronLocalizationCenterMass_ae L hL (c • u),
        electronLocalizationCenterMass_ae L hL u,
        Lp.coeFn_smul c (electronLocalizationCenterMass L hL u)] with y hc hu hs
      simp only [RingHom.id_apply]
      rw [hc, hs, Pi.smul_apply, hu]
      exact (electronLocalization L y).map_smul c u
    norm_map' := electronLocalizationCenterMass_norm L hL }

/-- Exact integrated complex pairing of two actual original-space states. -/
theorem electronLocalization_inner_resolution (L : ℝ) (hL : 0 < L)
    (u v : Spatial.Bosons.ElectronPhononSpace) :
    (∫ y : Spatial.EuclideanSpace3,
      ⟪electronLocalization L y u, electronLocalization L y v⟫_ℂ ∂volume) =
      ⟪u, v⟫_ℂ := by
  have h := (electronLocalizationCenterIsometry L hL).inner_map_map u v
  rw [L2.inner_def] at h
  change (∫ y : Spatial.EuclideanSpace3,
      ⟪electronLocalizationCenterMass L hL u y,
        electronLocalizationCenterMass L hL v y⟫_ℂ ∂volume) = ⟪u, v⟫_ℂ at h
  have ha := electronLocalizationCenterMass_ae L hL u
  have hb := electronLocalizationCenterMass_ae L hL v
  have heq :
      (fun y : Spatial.EuclideanSpace3 =>
        ⟪electronLocalizationCenterMass L hL u y,
          electronLocalizationCenterMass L hL v y⟫_ℂ) =ᵐ[volume]
      (fun y : Spatial.EuclideanSpace3 =>
        ⟪electronLocalization L y u, electronLocalization L y v⟫_ℂ) :=
    (ha.and hb).mono (fun y hy => by
      change ⟪electronLocalizationCenterMass L hL u y,
        electronLocalizationCenterMass L hL v y⟫_ℂ =
        ⟪electronLocalization L y u, electronLocalization L y v⟫_ℂ
      rw [hy.1, hy.2])
  exact (integral_congr_ae heq).symm.trans h

end Spatial.Analysis
