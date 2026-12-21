import ExcitationUpperBound.Analysis.RealConfigurationMultipliers
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
variable (a : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
  (hb : ∀ n Y, |a n Y| ≤ 1)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)

def realConfigurationSectorMultiplier (n : ℕ) : Spatial.Bosons.Sector n →L[ℂ] Spatial.Bosons.Sector n :=
  sectorSpatialMultiplier (fun n Y => (a n Y:ℂ))
    (fun n => Complex.continuous_ofReal.measurable.comp (ha n))
    (fun n Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb n Y)
    (fun n τ Y => congrArg Complex.ofReal (hp n τ Y)) n

theorem realConfigurationMultiplier_sector (u : Spatial.Bosons.BosonicFockSpace) (n : ℕ) :
    realConfigurationMultiplier a ha hb hp u n=realConfigurationSectorMultiplier a ha hb hp n (u n) := rfl

theorem realConfigurationSectorMultiplier_kernel (n : ℕ) (u : Spatial.Bosons.Sector n) :
    ∀ᵐ Y ∂sectorMeasure n,
      SpatialInteraction.physicalSector n (realConfigurationSectorMultiplier a ha hb hp n u) Y=
        (a n Y:ℂ) • SpatialInteraction.physicalSector n u Y :=
  (sectorSpatialMultiplier_ae _ _ _ _ n u).symm

theorem realConfigurationSectorMultiplier_pairing (n : ℕ) (u v : Spatial.Bosons.Sector n) :
    ⟪realConfigurationSectorMultiplier a ha hb hp n u,v⟫_ℂ=
      ⟪u,realConfigurationSectorMultiplier a ha hb hp n v⟫_ℂ := by
  have h1 := (SpatialInteraction.physicalSector n).inner_map_map (realConfigurationSectorMultiplier a ha hb hp n u) v
  have h2 := (SpatialInteraction.physicalSector n).inner_map_map u (realConfigurationSectorMultiplier a ha hb hp n v)
  rw [←h1,←h2,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [realConfigurationSectorMultiplier_kernel a ha hb hp n u,
    realConfigurationSectorMultiplier_kernel a ha hb hp n v] with Y hu hv
  rw [hu,hv,inner_smul_left,inner_smul_right,Complex.conj_ofReal]

end Spatial.Analysis
