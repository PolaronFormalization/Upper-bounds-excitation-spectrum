import ExcitationUpperBound.Analysis.RealConfigurationDiagonalGraphs
import StrongCoupling.Spatial.Occupation.OccupationActions
import StrongCoupling.Spatial.Fock.NumberConjugation
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable (a : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
  (hb : ∀ n Y, |a n Y| ≤ 1)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)

theorem realConfigurationMultiplier_phononForm_mem (u : PhononNumberFormGraph) :
    realConfigurationMultiplier a ha hb hp u.val ∈ (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (1/2)).domain := by
  let v : (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (1/2)).domain := u
  exact (realConfigurationMultiplier_scalarDiagonal a ha hb hp (fun n => ((n:ℝ)+1)^(1/2:ℝ)) v).choose

def realConfigurationPhononFormInput (u : PhononNumberFormGraph) : PhononNumberFormGraph :=
  ⟨realConfigurationMultiplier a ha hb hp u.val,realConfigurationMultiplier_phononForm_mem a ha hb hp u⟩

theorem realConfigurationPhononFormInput_val (u : PhononNumberFormGraph) :
    (realConfigurationPhononFormInput a ha hb hp u).val=realConfigurationMultiplier a ha hb hp u.val := rfl

theorem realConfigurationPhononFormInput_embedding (u : PhononNumberFormGraph) :
    numberDomainEmbedding (1/2) (by norm_num) (realConfigurationPhononFormInput a ha hb hp u)=
      realConfigurationMultiplier a ha hb hp (numberDomainEmbedding (1/2) (by norm_num) u) := by
  rw [numberDomainEmbedding_apply,numberDomainEmbedding_apply]
  rfl

theorem realConfigurationPhononFormInput_half_val (u : PhononNumberFormGraph) :
    (numberHalfWeightedInput (realConfigurationPhononFormInput a ha hb hp u)).val=
      realConfigurationMultiplier a ha hb hp (numberHalfWeightedInput u).val :=
  realConfigurationPhononFormInput_embedding a ha hb hp u

end Spatial.Analysis
