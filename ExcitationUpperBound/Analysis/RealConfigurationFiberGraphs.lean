import ExcitationUpperBound.Analysis.RealConfigurationNumberGraphs
import ExcitationUpperBound.Fiber.Domain
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}
variable (a : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
  (hb : ∀ n Y, |a n Y| ≤ 1)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)

theorem realConfigurationMultiplier_momentum_graph (B : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (hInv : ∀ n q Y, a n (configurationShift n q Y)=a n Y) (j : Fin 3)
    (u v : Spatial.Bosons.BosonicFockSpace) (huv : (u,v) ∈ (phononMomentum B j).graph) :
    (realConfigurationMultiplier a ha hb hp u,realConfigurationMultiplier a ha hb hp v) ∈ (phononMomentum B j).graph := by
  obtain ⟨w,hw,hv⟩ := (phononMomentum B j).mem_graph_iff.mp huv
  obtain ⟨hMw,hact⟩ := fockSpatialMultiplier_momentum (fun n Y => (a n Y:ℂ))
    (fun n => Complex.continuous_ofReal.measurable.comp (ha n)) (by norm_num : (0:ℝ) ≤ 1)
    (fun n Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb n Y)
    (fun n τ Y => congrArg Complex.ofReal (hp n τ Y)) B
    (fun n q Y => congrArg Complex.ofReal (hInv n q Y)) j w
  have hact' : phononMomentum B j ⟨realConfigurationMultiplier a ha hb hp w.val,hMw⟩=
      realConfigurationMultiplier a ha hb hp (phononMomentum B j w) := hact
  have hg := (phononMomentum B j).mem_graph ⟨realConfigurationMultiplier a ha hb hp w.val,hMw⟩
  rw [hact'] at hg
  simpa only [hw,hv] using hg

theorem realConfigurationMultiplier_fiber_mem (B : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (hInv : ∀ n q Y, a n (configurationShift n q Y)=a n Y) (u : (jointMomentumNumber B).domain) :
    realConfigurationMultiplier a ha hb hp u.val ∈ (jointMomentumNumber B).domain := by
  apply (jointMomentumNumber_domain B _).mpr
  constructor
  · apply (Submodule.mem_iInf _).mpr
    intro j
    exact (phononMomentum B j).mem_domain_of_mem_graph
      (realConfigurationMultiplier_momentum_graph a ha hb hp B hInv j _ _
        ((phononMomentum B j).mem_graph (originalFiberMomentumInput B u j)))
  · exact (Spatial.Bosons.phononNumberPower (1/2)).mem_domain_of_mem_graph
      (realConfigurationMultiplier_numberHalf_graph a ha hb hp _ _
        ((Spatial.Bosons.phononNumberPower (1/2)).mem_graph (originalFiberNumberInput B u)))

def realConfigurationFiberInput (B : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (hInv : ∀ n q Y, a n (configurationShift n q Y)=a n Y) (u : (jointMomentumNumber B).domain) :
    (jointMomentumNumber B).domain :=
  ⟨realConfigurationMultiplier a ha hb hp u.val,realConfigurationMultiplier_fiber_mem a ha hb hp B hInv u⟩

theorem realConfigurationFiberInput_momentum (B : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (hInv : ∀ n q Y, a n (configurationShift n q Y)=a n Y) (u : (jointMomentumNumber B).domain) (j : Fin 3) :
    phononMomentum B j (originalFiberMomentumInput B (realConfigurationFiberInput a ha hb hp B hInv u) j)=
      realConfigurationMultiplier a ha hb hp (phononMomentum B j (originalFiberMomentumInput B u j)) := by
  exact (phononMomentum B j).mem_graph_snd_inj ((phononMomentum B j).mem_graph _)
    (realConfigurationMultiplier_momentum_graph a ha hb hp B hInv j _ _
      ((phononMomentum B j).mem_graph (originalFiberMomentumInput B u j))) rfl

theorem realConfigurationFiberInput_numberHalf (B : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (hInv : ∀ n q Y, a n (configurationShift n q Y)=a n Y) (u : (jointMomentumNumber B).domain) :
    Spatial.Bosons.phononNumberPower (1/2) (originalFiberNumberInput B (realConfigurationFiberInput a ha hb hp B hInv u))=
      realConfigurationMultiplier a ha hb hp (Spatial.Bosons.phononNumberPower (1/2) (originalFiberNumberInput B u)) := by
  exact (Spatial.Bosons.phononNumberPower (1/2)).mem_graph_snd_inj ((Spatial.Bosons.phononNumberPower (1/2)).mem_graph _)
    (realConfigurationMultiplier_numberHalf_graph a ha hb hp _ _
      ((Spatial.Bosons.phononNumberPower (1/2)).mem_graph (originalFiberNumberInput B u))) rfl

end Spatial.Analysis
