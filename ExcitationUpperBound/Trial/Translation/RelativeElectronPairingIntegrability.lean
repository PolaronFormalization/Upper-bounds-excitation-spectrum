import ExcitationUpperBound.Trial.Projection.FiberProjectionOverlap
import ExcitationUpperBound.Trial.Electron.ElectronTranslationDerivatives

/-! The actual relative electron pairing is absolutely integrable whenever
the two physical electron sections are in L¹ as well as L². -/

noncomputable section
namespace Spatial
open MeasureTheory Analysis Bosons
open scoped InnerProductSpace
variable {J : Type*}

theorem relativeElectronPairing_inner (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (U V : Spatial.Bosons.ElectronPhononSpace)
    (y : Spatial.EuclideanSpace3) :
    ⟪U,(relativeFiberTranslation b P g y).compLpL 2 volume
      (electronTranslationL2 y V)⟫_ℂ=
      ∫ x,⟪U x,relativeFiberTranslation b P g y (V (x+y))⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(relativeFiberTranslation b P g y).coeFn_compLpL (electronTranslationL2 y V),
    electronTranslationL2_ae y V] with x hT hE
  rw [hT,hE]

theorem relativeElectronPairing_integrable (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (U V : Spatial.Bosons.ElectronPhononSpace)
    (hU : Integrable U) (hV : Integrable V) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      ⟪U,(relativeFiberTranslation b P g y).compLpL 2 volume
        (electronTranslationL2 y V)⟫_ℂ) := by
  apply (relativeFiberOverlap_integrable b P g hU hV).integral_prod_right.congr
  exact Filter.Eventually.of_forall (fun y => (relativeElectronPairing_inner b P g U V y).symm)

theorem relativeElectronPairing_integral (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (U V : Spatial.Bosons.ElectronPhononSpace)
    (hU : Integrable U) (hV : Integrable V) :
    ⟪fiberTrialProjection b P g U,fiberTrialProjection b P g V⟫_ℂ=
      ∫ y,⟪U,(relativeFiberTranslation b P g y).compLpL 2 volume
        (electronTranslationL2 y V)⟫_ℂ := by
  rw [fiberTrialProjection_inner b P g hU hV]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => (relativeElectronPairing_inner b P g U V y).symm)

end Spatial
