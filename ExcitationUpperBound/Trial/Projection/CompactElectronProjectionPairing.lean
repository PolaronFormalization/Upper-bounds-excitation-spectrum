import ExcitationUpperBound.Trial.Projection.FiberProjectionL2Pairing
import ExcitationUpperBound.Trial.Projection.FiberProjectionEnergyPairing

/-! Exact mass, kinetic and number pairings for compact physical electron
sections, expressed in the original Bochner L² space. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Spatial
open MeasureTheory Bosons Analysis
open scoped InnerProductSpace

variable {I J : Type*} [Countable I]
local notation "WeightedSobolev" => ResidualElectronSobolevSpace PhononNumberFormGraph
local notation "emb" => numberDomainEmbedding (1/2) (by norm_num)
local notation "W" => weylWeightedMap (1/2) (by norm_num) (by norm_num)
local notation "zeroIndex" => SobolevMultiIndex.zero 1

theorem compactElectronDerivativeProjection_eq (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (G : WeightedSobolev) (R : ℝ) (j : Fin 3)
    (hG : ∀ᵐ x ∂volume,R<‖x‖→G.val (sobolevFirstIndex j) x=0) :
    fiberTrialProjectionL1 b P g (compactElectronNumberDerivativeL1 G R j)=
      ∫ x,fiberTranslation b P x
        (emb ((electronWeylNumberSection g G).val (sobolevFirstIndex j) x)) := by
  rw [electronWeylComponentProjection_eq,fiberTrialProjectionL1_apply]
  apply fiberTrialProjection_congr
  filter_upwards [electronNumberGraphInclusionL1_ae
    (ballL2ToL1 (R+1) (G.val (sobolevFirstIndex j))),
    ballL2ToL1_ae_of_support (by linarith : R≤R+1) (G.val (sobolevFirstIndex j)) hG]
    with x hi hx
  change electronNumberGraphInclusionL1
    (ballL2ToL1 (R+1) (G.val (sobolevFirstIndex j))) x=_
  rw [hi,hx]

theorem compactElectronFiberFormInput_numberHalf (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (G : WeightedSobolev) (R : ℝ)
    (hG : ∀ᵐ x ∂volume,R<‖x‖→G.val zeroIndex x=0) :
    Spatial.Bosons.phononNumberPower (1/2)
      (originalFiberNumberInput b (compactElectronFiberFormInput b bN P g G R hG))=
      ∫ x,fiberTranslation b P x
        (numberHalfMap ((electronWeylNumberSection g G).val zeroIndex x)) := by
  unfold compactElectronFiberFormInput
  rw [fiberTrialFormInput_numberHalfMap,
    fiberTrialNumberProjection_numberHalfMap b P g
      (L1.integrable_coeFn (compactElectronNumberSectionL1 G R))]
  apply integral_congr_ae
  filter_upwards [compactElectronNumberSectionL1_ae G R hG,
    (W g).coeFn_compLpL (G.val zeroIndex)] with x hx hw
  change ((electronWeylNumberSection g G).val zeroIndex) x=W g (G.val zeroIndex x) at hw
  rw [hx,hw,weylWeightedMap_numberHalfMap]

theorem compactElectronComponentPairing_integrable (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (A : PhononNumberFormGraph→L[ℂ] Spatial.Bosons.BosonicFockSpace)
    (hA : ∀ z u,A (fiberNumberTranslation b P z u)=fiberTranslation b P z (A u))
    (F G : WeightedSobolev) (R : ℝ) (β γ : SobolevMultiIndex 1)
    (hF : ∀ᵐ x ∂volume,R<‖x‖→F.val β x=0)
    (hG : ∀ᵐ x ∂volume,R<‖x‖→G.val γ x=0) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      ⟪A.compLpL 2 volume ((electronWeylNumberSection g F).val β),
        A.compLpL 2 volume ((electronFiberNumberTranslate b bN P y
          (electronWeylNumberSection g G)).val γ)⟫_ℂ) :=
  fiberNumberTranslatedComponent_pairing_integrable b bN P A hA
    (electronWeylNumberSection g F) (electronWeylNumberSection g G) β γ
    (electronWeylNumberSection_component_integrable g F β
      (compactNumberSobolevComponent_integrable F R β hF))
    (electronWeylNumberSection_component_integrable g G γ
      (compactNumberSobolevComponent_integrable G R γ hG))

/-- The exact original mass pairing, with the positive electron translate. -/
theorem compactElectronFiberFormInput_mass_pairing (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F G : WeightedSobolev) (R : ℝ)
    (hF : ∀ᵐ x ∂volume,R<‖x‖→F.val zeroIndex x=0)
    (hG : ∀ᵐ x ∂volume,R<‖x‖→G.val zeroIndex x=0) :
    ⟪(compactElectronFiberFormInput b bN P g F R hF).val,
      (compactElectronFiberFormInput b bN P g G R hG).val⟫_ℂ=
      ∫ y,⟪numberWeightedElectronSobolevComponent zeroIndex (electronWeylNumberSection g F),
        numberWeightedElectronSobolevComponent zeroIndex (electronFiberNumberTranslate b bN P y
          (electronWeylNumberSection g G))⟫_ℂ := by
  rw [compactElectronFiberFormInput_val,compactElectronFiberFormInput_val,
    ←electronWeylComponentProjection_eq,←electronWeylComponentProjection_eq]
  exact fiberNumberComponentProjection_pairing b bN P emb
    (fiberNumberTranslation_embedding b P) _ _ zeroIndex zeroIndex
    (electronWeylNumberSection_component_integrable g F zeroIndex
      (compactNumberSobolevComponent_integrable F R zeroIndex hF))
    (electronWeylNumberSection_component_integrable g G zeroIndex
      (compactNumberSobolevComponent_integrable G R zeroIndex hG))

/-- The exact original shifted phonon kinetic pairing in each coordinate. -/
theorem compactElectronFiberFormInput_kinetic_pairing (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F G : WeightedSobolev) (R : ℝ)
    (hF : ∀ β,∀ᵐ x ∂volume,R<‖x‖→F.val β x=0)
    (hG : ∀ β,∀ᵐ x ∂volume,R<‖x‖→G.val β x=0) (j : Fin 3) :
    let u:=compactElectronFiberFormInput b bN P g F R (hF zeroIndex)
    let v:=compactElectronFiberFormInput b bN P g G R (hG zeroIndex)
    ⟪phononMomentum b j (originalFiberMomentumInput b u j)-(P j:ℂ)•u.val,
      phononMomentum b j (originalFiberMomentumInput b v j)-(P j:ℂ)•v.val⟫_ℂ=
      ∫ y,⟪numberWeightedElectronSobolevComponent (sobolevFirstIndex j)
          (electronWeylNumberSection g F),
        numberWeightedElectronSobolevComponent (sobolevFirstIndex j)
          (electronFiberNumberTranslate b bN P y (electronWeylNumberSection g G))⟫_ℂ := by
  dsimp only
  unfold compactElectronFiberFormInput
  rw [fiberTrialFormInput_kinetic_pairing,
    compactElectronDerivativeProjection_eq b P g F R j (hF _),
    compactElectronDerivativeProjection_eq b P g G R j (hG _)]
  exact fiberNumberComponentProjection_pairing b bN P emb
    (fiberNumberTranslation_embedding b P) _ _ (sobolevFirstIndex j) (sobolevFirstIndex j)
    (electronWeylNumberSection_component_integrable g F _
      (compactNumberSobolevComponent_integrable F R _ (hF _)))
    (electronWeylNumberSection_component_integrable g G _
      (compactNumberSobolevComponent_integrable G R _ (hG _)))

/-- The exact original number-half pairing. -/
theorem compactElectronFiberFormInput_number_pairing (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F G : WeightedSobolev) (R : ℝ)
    (hF : ∀ᵐ x ∂volume,R<‖x‖→F.val zeroIndex x=0)
    (hG : ∀ᵐ x ∂volume,R<‖x‖→G.val zeroIndex x=0) :
    ⟪Spatial.Bosons.phononNumberPower (1/2)
        (originalFiberNumberInput b (compactElectronFiberFormInput b bN P g F R hF)),
      Spatial.Bosons.phononNumberPower (1/2)
        (originalFiberNumberInput b (compactElectronFiberFormInput b bN P g G R hG))⟫_ℂ=
      ∫ y,⟪numberHalfMap.compLpL 2 volume ((electronWeylNumberSection g F).val zeroIndex),
        numberHalfMap.compLpL 2 volume ((electronFiberNumberTranslate b bN P y
          (electronWeylNumberSection g G)).val zeroIndex)⟫_ℂ := by
  rw [compactElectronFiberFormInput_numberHalf,compactElectronFiberFormInput_numberHalf]
  exact fiberNumberComponentProjection_pairing b bN P numberHalfMap
    (fiberNumberTranslation_numberHalfMap b P) _ _ zeroIndex zeroIndex
    (electronWeylNumberSection_component_integrable g F zeroIndex
      (compactNumberSobolevComponent_integrable F R zeroIndex hF))
    (electronWeylNumberSection_component_integrable g G zeroIndex
      (compactNumberSobolevComponent_integrable G R zeroIndex hG))

end Spatial
