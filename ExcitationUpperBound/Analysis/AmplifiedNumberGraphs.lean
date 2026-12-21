import ExcitationUpperBound.Analysis.BochnerDiagonalGraphs
import StrongCoupling.Spatial.Fock.FiberWeyl
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Constant bounded maps transport the original maximal physical number
graph whenever they transport the original Fock number graph. -/
theorem amplify_physicalNumberPower_graph (T : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace) (r : ℝ)
    (hT : ∀ u v : Spatial.Bosons.BosonicFockSpace, (u,v) ∈ (Spatial.Bosons.numberPower Spatial.Bosons.Sector r).graph →
      (T u,T v) ∈ (Spatial.Bosons.numberPower Spatial.Bosons.Sector r).graph)
    (U V : Spatial.Bosons.ElectronPhononSpace) (hUV : (U,V) ∈ (Spatial.Bosons.physicalNumberPower r).graph) :
    (amplify volume T U,amplify volume T V) ∈ (Spatial.Bosons.physicalNumberPower r).graph := by
  have h := (bochnerDiagonal_graph_iff_ae volume Spatial.Bosons.Sector (Spatial.Bosons.numberPowerCoefficient r) U V).mp hUV
  apply (bochnerDiagonal_graph_iff_ae volume Spatial.Bosons.Sector (Spatial.Bosons.numberPowerCoefficient r) _ _).mpr
  filter_upwards [h,amplify_ae volume T U,amplify_ae volume T V] with x hx hU hV
  rw [hU,hV]
  exact hT (U x) (V x) hx

end Spatial.Analysis
