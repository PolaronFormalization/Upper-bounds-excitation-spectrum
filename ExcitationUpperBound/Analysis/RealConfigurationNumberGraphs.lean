import ExcitationUpperBound.Analysis.RealConfigurationMultipliers
import ExcitationUpperBound.Analysis.AmplifiedNumberGraphs
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable (a : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
  (hb : ∀ n Y, |a n Y| ≤ 1)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)

theorem realConfigurationMultiplier_numberHalf_graph (u v : Spatial.Bosons.BosonicFockSpace)
    (huv : (u,v) ∈ (Spatial.Bosons.phononNumberPower (1/2)).graph) :
    (realConfigurationMultiplier a ha hb hp u,realConfigurationMultiplier a ha hb hp v) ∈
      (Spatial.Bosons.phononNumberPower (1/2)).graph := by
  obtain ⟨w,hw,hv⟩ := (Spatial.Bosons.phononNumberPower (1/2)).mem_graph_iff.mp huv
  obtain ⟨hMw,hact⟩ := fockSpatialMultiplier_numberHalf
    (fun n Y => (a n Y:ℂ))
    (fun n => Complex.continuous_ofReal.measurable.comp (ha n)) (by norm_num : (0:ℝ) ≤ 1)
    (fun n Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb n Y)
    (fun n τ Y => congrArg Complex.ofReal (hp n τ Y)) w
  have hg := (Spatial.Bosons.phononNumberPower (1/2)).mem_graph ⟨realConfigurationMultiplier a ha hb hp w.val,hMw⟩
  have hact' : Spatial.Bosons.phononNumberPower (1/2) ⟨realConfigurationMultiplier a ha hb hp w.val,hMw⟩=
      realConfigurationMultiplier a ha hb hp (Spatial.Bosons.phononNumberPower (1/2) w) := hact
  rw [hact'] at hg
  simpa only [hw,hv] using hg

theorem realConfigurationMultiplier_physicalNumberHalf_graph (U V : Spatial.Bosons.ElectronPhononSpace)
    (hUV : (U,V) ∈ (Spatial.Bosons.physicalNumberPower (1/2)).graph) :
    (amplify volume (realConfigurationMultiplier a ha hb hp) U,
      amplify volume (realConfigurationMultiplier a ha hb hp) V) ∈ (Spatial.Bosons.physicalNumberPower (1/2)).graph :=
  amplify_physicalNumberPower_graph _ _ (realConfigurationMultiplier_numberHalf_graph a ha hb hp) U V hUV

end Spatial.Analysis
