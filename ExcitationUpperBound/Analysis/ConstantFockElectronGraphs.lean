import ExcitationUpperBound.Fock.FullSpaceFourierDomains
import StrongCoupling.Spatial.Fock.SmoothProductCore
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem amplify_electronFourier (T : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace)
    (u : Spatial.Bosons.ElectronPhononSpace) :
    physicalFourierUnitary (amplify volume T u)=amplify volume T (physicalFourierUnitary u) :=
  smoothProduct_fourier_postcomp T u

/-- Any constant bounded phonon map commutes with the ORIGINAL maximal
electron multiplier graph. No differentiability or invertibility is assumed. -/
theorem amplify_electronMultiplier_graph (T : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace)
    (m : Spatial.EuclideanSpace3 → ℝ) (u v : Spatial.Bosons.ElectronPhononSpace)
    (hu : (u,v) ∈ (fourierMultiplier m).graph) :
    (amplify volume T u,amplify volume T v) ∈ (fourierMultiplier m).graph := by
  apply (fourierMultiplier_graph_iff_ae m _ _).mpr
  have h := (fourierMultiplier_graph_iff_ae m u v).mp hu
  rw [amplify_electronFourier,amplify_electronFourier]
  filter_upwards [h,amplify_ae volume T (physicalFourierUnitary u),
    amplify_ae volume T (physicalFourierUnitary v)] with p hp hx hy
  rw [hx,hy,←hp,map_smul]

theorem amplify_freeMomentumModulus_graph (T : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace)
    (u : freeMomentumModulus.domain) :
    (amplify volume T u.val,amplify volume T (freeMomentumModulus u)) ∈ freeMomentumModulus.graph := by
  have hs := freeMomentumModulus.mem_graph u
  have he := congrArg (fun A : Spatial.Bosons.ElectronPhononSpace →ₗ.[ℂ] Spatial.Bosons.ElectronPhononSpace => A.graph)
    freeMomentumModulus_eq_absoluteMomentumPower
  rw [he] at hs ⊢
  exact amplify_electronMultiplier_graph T (fun p => ‖p‖^(1:ℝ)) _ _ hs

end Spatial.Analysis
