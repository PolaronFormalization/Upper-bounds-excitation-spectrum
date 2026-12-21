import ExcitationUpperBound.Trial.Projection.CompactElectronSingularProjection
import ExcitationUpperBound.Pekar.PolarizedEnergyCompletion

/-! Exact projection of the original full-space energy into a fixed
momentum fiber, including locality of every form component. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace Spatial
open MeasureTheory Bosons Analysis Operators SpatialInteraction.GrossTransform
open scoped InnerProductSpace

variable {I J : Type*} [Countable I]
local notation "WeightedSobolev" => ResidualElectronSobolevSpace PhononNumberFormGraph
local notation "zeroIndex" => SobolevMultiIndex.zero 1
local notation "emb" => numberDomainEmbedding (1/2) (by norm_num)
local notation "cv" => dilationAmplitude (2*Real.pi)

def electronFullPhysicalEnergyKernel (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (α : ℝ) (hα : 1≤α)
    (P : Spatial.EuclideanSpace3) (F G : WeightedSobolev) (y : Spatial.EuclideanSpace3) : ℂ :=
  fullSpacePhysicalForm α hα
    (show freeFormOperator.domain from numberWeightedElectronSobolevFormInput F)
    (show freeFormOperator.domain from
      numberWeightedElectronSobolevFormInput (electronFiberNumberTranslate b bN P y G))

theorem electronFullPhysicalEnergyKernel_eq (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (α : ℝ) (hα : 1≤α)
    (P : Spatial.EuclideanSpace3) (F G : WeightedSobolev) (y : Spatial.EuclideanSpace3) :
    electronFullPhysicalEnergyKernel b bN α hα P F G y=
      (∑ j : Fin 3,⟪numberWeightedElectronSobolevComponent (sobolevFirstIndex j) F,
        numberWeightedElectronSobolevComponent (sobolevFirstIndex j)
          (electronFiberNumberTranslate b bN P y G)⟫_ℂ)+
      ((α⁻¹^2:ℝ):ℂ)*⟪numberHalfMap.compLpL 2 volume (F.val zeroIndex),
        numberHalfMap.compLpL 2 volume ((electronFiberNumberTranslate b bN P y G).val zeroIndex)⟫_ℂ+
      electronFullSingularInteractionKernel b bN α hα P (-cv) F G y :=
  fullSpacePhysicalForm_numberWeightedSobolev_pairing α hα F _

theorem electronFullPhysicalEnergyKernel_integrable (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (α : ℝ) (hα : 1≤α)
    (P : Spatial.EuclideanSpace3) (F G : WeightedSobolev) (R : ℝ)
    (hF : ∀ β,∀ᵐ x ∂volume,R<‖x‖→F.val β x=0)
    (hG : ∀ β,∀ᵐ x ∂volume,R<‖x‖→G.val β x=0) :
    Integrable (electronFullPhysicalEnergyKernel b bN α hα P F G) := by
  have hk (j : Fin 3) := fiberNumberTranslatedComponent_pairing_integrable b bN P emb
    (fiberNumberTranslation_embedding b P) F G (sobolevFirstIndex j) (sobolevFirstIndex j)
    (compactNumberSobolevComponent_integrable F R _ (hF _))
    (compactNumberSobolevComponent_integrable G R _ (hG _))
  have hn := (fiberNumberTranslatedComponent_pairing_integrable b bN P numberHalfMap
    (fiberNumberTranslation_numberHalfMap b P) F G zeroIndex zeroIndex
    (compactNumberSobolevComponent_integrable F R _ (hF _))
    (compactNumberSobolevComponent_integrable G R _ (hG _))).const_mul (((α⁻¹^2:ℝ):ℂ))
  have hs := electronFullSingularInteractionKernel_integrable b bN α hα P (-cv) F G R
    (hF zeroIndex) (hG zeroIndex)
  have hh := ((integrable_finsetSum Finset.univ (fun j _ => hk j)).add hn).add hs
  apply hh.congr
  exact Filter.Eventually.of_forall (fun y => (electronFullPhysicalEnergyKernel_eq b bN α hα P F G y).symm)

theorem fiberNumberTranslatedComponent_pairing_zero (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (P y : Spatial.EuclideanSpace3)
    (A : PhononNumberFormGraph→L[ℂ] Spatial.Bosons.BosonicFockSpace)
    (hA : ∀ z u,A (fiberNumberTranslation b P z u)=fiberTranslation b P z (A u))
    (F G : WeightedSobolev) (R : ℝ) (β γ : SobolevMultiIndex 1)
    (hF : ∀ᵐ x ∂volume,R<‖x‖→F.val β x=0)
    (hG : ∀ᵐ x ∂volume,R<‖x‖→G.val γ x=0) (hy : 2*R<‖y‖) :
    ⟪A.compLpL 2 volume (F.val β),
      A.compLpL 2 volume ((electronFiberNumberTranslate b bN P y G).val γ)⟫_ℂ=0 := by
  rw [fiberNumberTranslatedComponent_inner b bN P y A hA]
  apply integral_eq_zero_of_ae
  have hp := (measurePreserving_add_right (volume : Measure Spatial.EuclideanSpace3) y).quasiMeasurePreserving
  filter_upwards [hF,hp.ae hG] with x hx hxy
  by_cases hxR : R<‖x‖
  · simp only [hx hxR,map_zero,inner_zero_left,Pi.zero_apply]
  · have hxyR : R<‖x+y‖ := by
      have hn : ‖y‖≤‖x+y‖+‖x‖ := by
        simpa only [add_sub_cancel_left] using norm_sub_le (x+y) x
      linarith
    simp only [hxy hxyR,map_zero,inner_zero_right,Pi.zero_apply]

/-- Locality of the original singular full form in the electron variable. -/
theorem electronFullPhysicalEnergyKernel_zero (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (α : ℝ) (hα : 1≤α)
    (P : Spatial.EuclideanSpace3) (F G : WeightedSobolev) (R : ℝ)
    (hF : ∀ β,∀ᵐ x ∂volume,R<‖x‖→F.val β x=0)
    (hG : ∀ β,∀ᵐ x ∂volume,R<‖x‖→G.val β x=0)
    (y : Spatial.EuclideanSpace3) (hy : 2*R<‖y‖) :
    electronFullPhysicalEnergyKernel b bN α hα P F G y=0 := by
  rw [electronFullPhysicalEnergyKernel_eq]
  have hk (j : Fin 3) : ⟪numberWeightedElectronSobolevComponent (sobolevFirstIndex j) F,
      numberWeightedElectronSobolevComponent (sobolevFirstIndex j)
        (electronFiberNumberTranslate b bN P y G)⟫_ℂ=0 :=
    fiberNumberTranslatedComponent_pairing_zero b bN P y emb (fiberNumberTranslation_embedding b P)
      F G R _ _ (hF _) (hG _) hy
  rw [fiberNumberTranslatedComponent_pairing_zero b bN P y numberHalfMap
      (fiberNumberTranslation_numberHalfMap b P) F G R _ _ (hF _) (hG _) hy,
    electronFullSingularInteractionKernel_zero b bN α hα P (-cv) F G R
      (hF zeroIndex) (hG zeroIndex) y hy]
  simp only [hk,Finset.sum_const_zero,mul_zero,add_zero]

/-- The entire original fiber form is the integral of the original full form. -/
theorem compactElectronFiberFormInput_energy_pairing (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (α : ℝ) (hα : 1≤α)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (F G : WeightedSobolev) (R : ℝ)
    (hF : ∀ β,∀ᵐ x ∂volume,R<‖x‖→F.val β x=0)
    (hG : ∀ β,∀ᵐ x ∂volume,R<‖x‖→G.val β x=0) :
    fiberHamiltonianForm b α hα P
      (compactElectronFiberFormInput b bN P g F R (hF zeroIndex))
      (compactElectronFiberFormInput b bN P g G R (hG zeroIndex))=
      ∫ y,electronFullPhysicalEnergyKernel b bN α hα P
        (electronWeylNumberSection g F) (electronWeylNumberSection g G) y := by
  have hk (j : Fin 3) := compactElectronComponentPairing_integrable b bN P g emb
    (fiberNumberTranslation_embedding b P) F G R (sobolevFirstIndex j) (sobolevFirstIndex j)
    (hF _) (hG _)
  have hn := compactElectronComponentPairing_integrable b bN P g numberHalfMap
    (fiberNumberTranslation_numberHalfMap b P) F G R zeroIndex zeroIndex (hF _) (hG _)
  have hs := electronFullSingularInteractionKernel_integrable b bN α hα P (-cv)
    (electronWeylNumberSection g F) (electronWeylNumberSection g G) R
    (electronWeylNumberSection_component_support g F R zeroIndex (hF _))
    (electronWeylNumberSection_component_support g G R zeroIndex (hG _))
  rw [fiberHamiltonianForm_pairing_physical]
  simp_rw [compactElectronFiberFormInput_kinetic_pairing b bN P g F G R hF hG]
  rw [compactElectronFiberFormInput_number_pairing,compactElectronFiberFormInput_interaction_pairing]
  simp_rw [electronFullPhysicalEnergyKernel_eq]
  simp only [numberWeightedElectronSobolevComponent_apply,numberWeightedElectronSobolevAmbient_component]
  have hsum := integrable_finsetSum Finset.univ (fun j _ => hk j)
  have h1 := integral_add (hsum.add (hn.const_mul (((α⁻¹^2:ℝ):ℂ)))) hs
  have h2 := integral_add hsum (hn.const_mul (((α⁻¹^2:ℝ):ℂ)))
  simp only [Pi.add_apply] at h1 h2
  rw [h1,h2,integral_finsetSum Finset.univ (fun j _ => hk j),integral_const_mul]

end Spatial
