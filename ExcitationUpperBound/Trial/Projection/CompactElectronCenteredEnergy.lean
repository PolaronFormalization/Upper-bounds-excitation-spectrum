import ExcitationUpperBound.Trial.Projection.CompactElectronPhysicalEnergy

/-! The exact centered energy kernel after the physical Pekar displacement.
This is the bridge from the original singular Hamiltonian to the three
literal electron, number, and shifted-field estimates. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency.types false
namespace Spatial
open MeasureTheory Bosons Analysis Operators SpatialInteraction.GrossTransform
open scoped InnerProductSpace

variable {I J : Type*} [Countable I]
local notation "WeightedSobolev" => ResidualElectronSobolevSpace PhononNumberFormGraph
local notation "zeroIndex" => SobolevMultiIndex.zero 1
local notation "emb" => numberDomainEmbedding (1/2) (by norm_num)

theorem electronWeylNumberSection_component_inner (g : Spatial.Bosons.OneBoson)
    (F G : WeightedSobolev) (β γ : SobolevMultiIndex 1) :
    ⟪numberWeightedElectronSobolevComponent β (electronWeylNumberSection g F),
      numberWeightedElectronSobolevComponent γ (electronWeylNumberSection g G)⟫_ℂ=
      ⟪numberWeightedElectronSobolevComponent β F,numberWeightedElectronSobolevComponent γ G⟫_ℂ := by
  rw [electronWeylNumberSection_ambient_component,electronWeylNumberSection_ambient_component,
    L2.inner_def (𝕜 := ℂ),L2.inner_def (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [(Spatial.Bosons.weylUnitary g).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
      (numberWeightedElectronSobolevComponent β F),
    (Spatial.Bosons.weylUnitary g).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
      (numberWeightedElectronSobolevComponent γ G)] with x hF hG
  rw [hF,hG]
  exact (Spatial.Bosons.weylUnitary g).inner_map_map _ _

def pekarCompactCenteredEnergyKernel (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (hα : 1≤α) (P : Spatial.EuclideanSpace3) (F G : WeightedSobolev)
    (y : Spatial.EuclideanSpace3) : ℂ :=
  let K:=electronRelativeNumberSection b bN P (pekarCoherentDisplacement α P) y G
  pekarElectronVectorSesq bF pekarCenteredMinimizer pekarCenteredMinimizer_mass
      pekarCenteredMinimizer_energy (numberWeightedElectronSobolevAmbient F)
        (numberWeightedElectronSobolevAmbient K)+
    ((α⁻¹^2:ℝ):ℂ)*⟪numberHalfMap.compLpL 2 volume (F.val zeroIndex),
      numberHalfMap.compLpL 2 volume (K.val zeroIndex)⟫_ℂ+
    pekarShiftedFullSpacePairing α hα (momentumDressedPekarField α P) F K

theorem pekarCompactCenteredEnergyKernel_eq (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (hα : 1≤α) (P : Spatial.EuclideanSpace3) (F G : WeightedSobolev)
    (y : Spatial.EuclideanSpace3) :
    let g:=pekarCoherentDisplacement α P
    pekarCompactCenteredEnergyKernel b bN bF α hα P F G y=
      electronFullPhysicalEnergyKernel b bN α hα P (electronWeylNumberSection g F)
        (electronWeylNumberSection g G) y-
      ((pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass):ℝ):ℂ)*
        ⟪numberWeightedElectronSobolevComponent zeroIndex (electronWeylNumberSection g F),
          numberWeightedElectronSobolevComponent zeroIndex (electronFiberNumberTranslate b bN P y
            (electronWeylNumberSection g G))⟫_ℂ := by
  dsimp only
  unfold electronFullPhysicalEnergyKernel
  rw [←electronRelativeNumberSection_weyl b bN P (pekarCoherentDisplacement α P) y G,
    electronWeylNumberSection_formInput,electronWeylNumberSection_formInput,
    electronWeylNumberSection_component_inner]
  exact (fullSpacePhysicalForm_momentum_pekar_pairing bF α hα P F
    (electronRelativeNumberSection b bN P (pekarCoherentDisplacement α P) y G)).symm

theorem pekarCompactCenteredEnergyKernel_integrable (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (hα : 1≤α) (P : Spatial.EuclideanSpace3) (F G : WeightedSobolev) (R : ℝ)
    (hF : ∀ β,∀ᵐ x ∂volume,R<‖x‖→F.val β x=0)
    (hG : ∀ β,∀ᵐ x ∂volume,R<‖x‖→G.val β x=0) :
    Integrable (pekarCompactCenteredEnergyKernel b bN bF α hα P F G) := by
  let g:=pekarCoherentDisplacement α P
  have he := electronFullPhysicalEnergyKernel_integrable b bN α hα P
    (electronWeylNumberSection g F) (electronWeylNumberSection g G) R
    (fun β => electronWeylNumberSection_component_support g F R β (hF β))
    (fun β => electronWeylNumberSection_component_support g G R β (hG β))
  have hm := compactElectronComponentPairing_integrable b bN P g emb
    (fiberNumberTranslation_embedding b P) F G R zeroIndex zeroIndex (hF _) (hG _)
  apply (he.sub (hm.const_mul
    (((pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass):ℝ):ℂ)))).congr
  exact Filter.Eventually.of_forall (fun y => (pekarCompactCenteredEnergyKernel_eq b bN bF α hα P F G y).symm)

set_option maxHeartbeats 120000 in
/-- Compact support is retained by the completed centered kernel. -/
theorem pekarCompactCenteredEnergyKernel_zero (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (hα : 1≤α) (P : Spatial.EuclideanSpace3) (F G : WeightedSobolev) (R : ℝ)
    (hF : ∀ β,∀ᵐ x ∂volume,R<‖x‖→F.val β x=0)
    (hG : ∀ β,∀ᵐ x ∂volume,R<‖x‖→G.val β x=0)
    (y : Spatial.EuclideanSpace3) (hy : 2*R<‖y‖) :
    pekarCompactCenteredEnergyKernel b bN bF α hα P F G y=0 := by
  let g:=pekarCoherentDisplacement α P
  have hWF (β : SobolevMultiIndex 1) := electronWeylNumberSection_component_support g F R β (hF β)
  have hWG (β : SobolevMultiIndex 1) := electronWeylNumberSection_component_support g G R β (hG β)
  have he := electronFullPhysicalEnergyKernel_zero b bN α hα P
    (electronWeylNumberSection g F) (electronWeylNumberSection g G) R hWF hWG y hy
  have hm : ⟪numberWeightedElectronSobolevComponent zeroIndex (electronWeylNumberSection g F),
      numberWeightedElectronSobolevComponent zeroIndex (electronFiberNumberTranslate b bN P y
        (electronWeylNumberSection g G))⟫_ℂ=0 :=
      fiberNumberTranslatedComponent_pairing_zero b bN P y emb (fiberNumberTranslation_embedding b P)
        (electronWeylNumberSection g F) (electronWeylNumberSection g G) R zeroIndex zeroIndex
          (hWF zeroIndex) (hWG zeroIndex) hy
  have hh := pekarCompactCenteredEnergyKernel_eq b bN bF α hα P F G y
  dsimp only at hh
  dsimp only [g] at he hm
  rw [he,hm,mul_zero,sub_zero] at hh
  exact hh

/-- Exact centered physical pairing, ready for the correction energy estimates. -/
theorem compactElectronFiberFormInput_centered_pairing (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (hα : 1≤α) (P : Spatial.EuclideanSpace3) (F G : WeightedSobolev) (R : ℝ)
    (hF : ∀ β,∀ᵐ x ∂volume,R<‖x‖→F.val β x=0)
    (hG : ∀ β,∀ᵐ x ∂volume,R<‖x‖→G.val β x=0) :
    let g:=pekarCoherentDisplacement α P
    let u:=compactElectronFiberFormInput b bN P g F R (hF zeroIndex)
    let v:=compactElectronFiberFormInput b bN P g G R (hG zeroIndex)
    fiberHamiltonianForm b α hα P u v-
      ((pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass):ℝ):ℂ)*⟪u.val,v.val⟫_ℂ=
      ∫ y,pekarCompactCenteredEnergyKernel b bN bF α hα P F G y := by
  dsimp only
  let g:=pekarCoherentDisplacement α P
  have he := electronFullPhysicalEnergyKernel_integrable b bN α hα P
    (electronWeylNumberSection g F) (electronWeylNumberSection g G) R
    (fun β => electronWeylNumberSection_component_support g F R β (hF β))
    (fun β => electronWeylNumberSection_component_support g G R β (hG β))
  have hm := compactElectronComponentPairing_integrable b bN P g emb
    (fiberNumberTranslation_embedding b P) F G R zeroIndex zeroIndex (hF _) (hG _)
  rw [compactElectronFiberFormInput_energy_pairing b bN α hα P g F G R hF hG,
    compactElectronFiberFormInput_mass_pairing]
  simp only [numberWeightedElectronSobolevComponent_apply,numberWeightedElectronSobolevAmbient_component]
  rw [←integral_const_mul,←integral_sub he (hm.const_mul
    (((pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass):ℝ):ℂ)))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => (pekarCompactCenteredEnergyKernel_eq b bN bF α hα P F G y).symm)

end Spatial
