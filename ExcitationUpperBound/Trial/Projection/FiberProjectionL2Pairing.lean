import ExcitationUpperBound.Trial.Translation.RelativeElectronSobolevSections
import ExcitationUpperBound.Trial.Projection.CompactElectronFormInput
import StrongCoupling.Spatial.Fock.WeylLipschitz

/-! Exact projected pairings in the original Bochner L² electron space. -/

noncomputable section
set_option maxHeartbeats 600000
namespace Spatial
open MeasureTheory Bosons Analysis
open scoped InnerProductSpace

variable {I J : Type*} [Countable I]
local notation "WeightedSobolev" => ResidualElectronSobolevSpace PhononNumberFormGraph
local notation "W" => weylWeightedMap (1/2) (by norm_num) (by norm_num)

theorem fiberTranslationIntegral_pairing (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) {F G : Spatial.EuclideanSpace3→Spatial.Bosons.BosonicFockSpace}
    (hF : Integrable F) (hG : Integrable G) :
    ⟪∫ x,fiberTranslation b P x (F x),∫ x,fiberTranslation b P x (G x)⟫_ℂ=
      ∫ y,∫ x,⟪F x,fiberTranslation b P y (G (x+y))⟫_ℂ := by
  simpa only [fiberTrialProjection,fiberTrialIntegrand,relativeFiberTranslation_apply,
    Spatial.Bosons.weylUnitary_symm,neg_zero,weyl_zero_apply] using fiberTrialProjection_inner b P 0 hF hG

theorem fiberTranslationIntegral_kernel_integrable (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) {F G : Spatial.EuclideanSpace3→Spatial.Bosons.BosonicFockSpace}
    (hF : Integrable F) (hG : Integrable G) :
    Integrable (fun y : Spatial.EuclideanSpace3 => ∫ x,⟪F x,fiberTranslation b P y (G (x+y))⟫_ℂ) := by
  simpa only [relativeFiberTranslation_apply,Spatial.Bosons.weylUnitary_symm,neg_zero,weyl_zero_apply] using
    (relativeFiberOverlap_integrable b P 0 hF hG).integral_prod_right

theorem fiberNumberTranslatedComponent_inner (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (P y : Spatial.EuclideanSpace3)
    (A : PhononNumberFormGraph→L[ℂ] Spatial.Bosons.BosonicFockSpace)
    (hA : ∀ z u,A (fiberNumberTranslation b P z u)=fiberTranslation b P z (A u))
    (F G : WeightedSobolev) (β γ : SobolevMultiIndex 1) :
    ⟪A.compLpL 2 volume (F.val β),
      A.compLpL 2 volume ((electronFiberNumberTranslate b bN P y G).val γ)⟫_ℂ=
      ∫ x,⟪A (F.val β x),fiberTranslation b P y (A (G.val γ (x+y)))⟫_ℂ := by
  rw [L2.inner_def,electronFiberNumberTranslate_component]
  apply integral_congr_ae
  filter_upwards [A.coeFn_compLpL (F.val β),
    A.coeFn_compLpL ((fiberNumberTranslation b P y).compLpL 2 volume (electronTranslationL2 y (G.val γ))),
    (fiberNumberTranslation b P y).coeFn_compLpL (electronTranslationL2 y (G.val γ)),
    electronTranslationL2_ae y (G.val γ)] with x hF hG hT hE
  rw [hF,hG,hT,hE,hA]

theorem fiberNumberTranslatedComponent_pairing_integrable (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (P : Spatial.EuclideanSpace3)
    (A : PhononNumberFormGraph→L[ℂ] Spatial.Bosons.BosonicFockSpace)
    (hA : ∀ z u,A (fiberNumberTranslation b P z u)=fiberTranslation b P z (A u))
    (F G : WeightedSobolev) (β γ : SobolevMultiIndex 1)
    (hF : Integrable (F.val β)) (hG : Integrable (G.val γ)) :
    Integrable (fun y : Spatial.EuclideanSpace3 => ⟪A.compLpL 2 volume (F.val β),
      A.compLpL 2 volume ((electronFiberNumberTranslate b bN P y G).val γ)⟫_ℂ) := by
  apply (fiberTranslationIntegral_kernel_integrable b P
    (A.integrable_comp hF) (A.integrable_comp hG)).congr
  exact Filter.Eventually.of_forall (fun y =>
    (fiberNumberTranslatedComponent_inner b bN P y A hA F G β γ).symm)

theorem fiberNumberComponentProjection_pairing (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (P : Spatial.EuclideanSpace3)
    (A : PhononNumberFormGraph→L[ℂ] Spatial.Bosons.BosonicFockSpace)
    (hA : ∀ z u,A (fiberNumberTranslation b P z u)=fiberTranslation b P z (A u))
    (F G : WeightedSobolev) (β γ : SobolevMultiIndex 1)
    (hF : Integrable (F.val β)) (hG : Integrable (G.val γ)) :
    ⟪∫ x,fiberTranslation b P x (A (F.val β x)),
      ∫ x,fiberTranslation b P x (A (G.val γ x))⟫_ℂ=
      ∫ y,⟪A.compLpL 2 volume (F.val β),
        A.compLpL 2 volume ((electronFiberNumberTranslate b bN P y G).val γ)⟫_ℂ := by
  rw [fiberTranslationIntegral_pairing b P (A.integrable_comp hF) (A.integrable_comp hG)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => (fiberNumberTranslatedComponent_inner b bN P y A hA F G β γ).symm)

theorem compactNumberSobolevComponent_integrable (G : WeightedSobolev) (R : ℝ)
    (β : SobolevMultiIndex 1) (hG : ∀ᵐ x ∂volume,R<‖x‖→G.val β x=0) :
    Integrable (G.val β) :=
  (L1.integrable_coeFn (ballL2ToL1 (R+1) (G.val β))).congr
    (ballL2ToL1_ae_of_support (by linarith : R≤R+1) _ hG)

theorem electronWeylNumberSection_component_integrable (g : Spatial.Bosons.OneBoson) (G : WeightedSobolev)
    (β : SobolevMultiIndex 1) (hG : Integrable (G.val β)) :
    Integrable ((electronWeylNumberSection g G).val β) := by
  rw [electronWeylNumberSection_component]
  exact ((W g).integrable_comp hG).congr ((W g).coeFn_compLpL (G.val β)).symm

theorem electronWeylComponentProjection_eq (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson) (G : WeightedSobolev) (β : SobolevMultiIndex 1) :
    (∫ x,fiberTranslation b P x
      (numberDomainEmbedding (1/2) (by norm_num) ((electronWeylNumberSection g G).val β x)))=
      fiberTrialProjection b P g (fun x => numberDomainEmbedding (1/2) (by norm_num) (G.val β x)) := by
  unfold fiberTrialProjection
  apply integral_congr_ae
  filter_upwards [(W g).coeFn_compLpL (G.val β)] with x hx
  change (W g).compLpL 2 volume (G.val β) x=W g (G.val β x) at hx
  change fiberTranslation b P x (numberDomainEmbedding (1/2) (by norm_num)
    ((W g).compLpL 2 volume (G.val β) x))=_
  rw [hx]
  exact congrArg (fiberTranslation b P x)
    (weylWeightedInput_embedding (1/2) (by norm_num) (by norm_num) g (G.val β x))

end Spatial
