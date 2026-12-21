import ExcitationUpperBound.Analysis.RealConfigurationNumberGraphs
import ExcitationUpperBound.Analysis.ConstantFockElectronGraphs
import StrongCoupling.Spatial.Energy.HermitianCutoffForms
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform
variable (a : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
  (hb : ∀ n Y, |a n Y| ≤ 1)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)

theorem realConfigurationMultiplier_freeForm_mem (u : Spatial.Bosons.FreeFormDomain) :
    amplify volume (realConfigurationMultiplier a ha hb hp) u.val ∈ freeFormOperator.domain := by
  rw [freeForm_domain_intersection]
  refine ⟨freeMomentumModulus.mem_domain_of_mem_graph
    (amplify_freeMomentumModulus_graph _ ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩),?_⟩
  exact (Spatial.Bosons.physicalNumberPower (1/2)).mem_domain_of_mem_graph
    (realConfigurationMultiplier_physicalNumberHalf_graph a ha hb hp _ _
      ((Spatial.Bosons.physicalNumberPower (1/2)).mem_graph (uniformRootInput u)))

def realConfigurationFormInput (u : Spatial.Bosons.FreeFormDomain) : Spatial.Bosons.FreeFormDomain :=
  ⟨amplify volume (realConfigurationMultiplier a ha hb hp) u.val,
    realConfigurationMultiplier_freeForm_mem a ha hb hp u⟩

theorem realConfigurationFormInput_val (u : Spatial.Bosons.FreeFormDomain) :
    (realConfigurationFormInput a ha hb hp u).val=amplify volume (realConfigurationMultiplier a ha hb hp) u.val := rfl

theorem realConfigurationFormInput_momentum (u : Spatial.Bosons.FreeFormDomain) :
    freeMomentumModulus ⟨(realConfigurationFormInput a ha hb hp u).val,
      freeForm_momentum_mem (show freeFormOperator.domain from realConfigurationFormInput a ha hb hp u)⟩=
    amplify volume (realConfigurationMultiplier a ha hb hp)
      (freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩) := by
  have h := amplify_freeMomentumModulus_graph (realConfigurationMultiplier a ha hb hp)
    ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩
  exact freeMomentumModulus.mem_graph_snd_inj
    (freeMomentumModulus.mem_graph _) h rfl

theorem realConfigurationFormInput_numberHalf (u : Spatial.Bosons.FreeFormDomain) :
    Spatial.Bosons.physicalNumberPower (1/2) (uniformRootInput (realConfigurationFormInput a ha hb hp u))=
      amplify volume (realConfigurationMultiplier a ha hb hp)
        (Spatial.Bosons.physicalNumberPower (1/2) (uniformRootInput u)) := by
  have h := realConfigurationMultiplier_physicalNumberHalf_graph a ha hb hp _ _
    ((Spatial.Bosons.physicalNumberPower (1/2)).mem_graph (uniformRootInput u))
  exact (Spatial.Bosons.physicalNumberPower (1/2)).mem_graph_snd_inj
    ((Spatial.Bosons.physicalNumberPower (1/2)).mem_graph _) h rfl

end Spatial.Analysis
