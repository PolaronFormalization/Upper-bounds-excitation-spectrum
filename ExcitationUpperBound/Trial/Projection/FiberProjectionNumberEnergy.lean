import ExcitationUpperBound.Trial.Projection.FiberProjectionFormDomain
import ExcitationUpperBound.Trial.Projection.FiberProjectionOverlap

/-!
# Exact number energy of the physical projection

The unscaled original number-half operator is moved through a Bochner
integral on its complete graph. Its resulting action and polarized energy
are identities on the physical Fock space, with no additional domain
assumption on the pointwise electron section.
-/

noncomputable section
set_option autoImplicit false

namespace Spatial

open MeasureTheory Bosons Analysis
open scoped InnerProductSpace

variable {J : Type*}

theorem secondQuantizationNumberGraph_numberHalfMap
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (U : Spatial.Bosons.OneBoson ≃ₗᵢ[ℂ] Spatial.Bosons.OneBoson)
    (u : PhononNumberFormGraph) :
    numberHalfMap (secondQuantizationNumberGraph b U u) =
      secondQuantization b U (numberHalfMap u) := by
  have hi : secondQuantizationNumberInput b U (numberHalfWeightedInput u) =
      numberHalfWeightedInput (secondQuantizationNumberGraph b U u) := by
    apply Subtype.ext
    exact (secondQuantizationNumberGraph_embedding b U u).symm
  have h := secondQuantization_numberHalf b U (numberHalfWeightedInput u)
  rw [hi] at h
  exact h

theorem fiberNumberTranslation_numberHalfMap
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P x : Spatial.EuclideanSpace3)
    (u : PhononNumberFormGraph) :
    numberHalfMap (fiberNumberTranslation b P x u) =
      fiberTranslation b P x (numberHalfMap u) := by
  rw [fiberNumberTranslation_apply, map_smul, secondQuantizationNumberGraph_numberHalfMap]
  rfl

/-- The actual number-half action on each graph-valued trial integrand. -/
theorem fiberTrialNumberIntegrand_numberHalfMap
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F : Spatial.EuclideanSpace3 → PhononNumberFormGraph) (x : Spatial.EuclideanSpace3) :
    numberHalfMap (fiberTrialNumberIntegrand b P g F x) =
      fiberTranslation b P x (numberHalfExtended g (F x)) := by
  rw [fiberTrialNumberIntegrand, fiberNumberTranslation_numberHalfMap,
    weylWeightedMap_numberHalfMap]

/-- Number-half differentiation commutes with the original physical integral. -/
theorem fiberTrialNumberProjection_numberHalfMap
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    {F : Spatial.EuclideanSpace3 → PhononNumberFormGraph} (hF : Integrable F) :
    numberHalfMap (fiberTrialNumberProjection b P g F) =
      ∫ x, fiberTranslation b P x (numberHalfExtended g (F x)) := by
  rw [fiberTrialNumberProjection, ← numberHalfMap.integral_comp_comm
    (fiberTrialNumberIntegrand_integrable b P g hF)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fiberTrialNumberIntegrand_numberHalfMap b P g F)

/-- Exact identification with the original form-domain number action. -/
theorem fiberTrialFormInput_numberHalfMap
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F : IntegrableElectronNumberGraph) (D : Fin 3 → IntegrableElectronPhononSpace)
    (hD : ∀ j : Fin 3, HasDerivAt
      (fun t : ℝ => electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ))
        (electronNumberGraphInclusionL1 F)) (D j) 0) :
    Spatial.Bosons.phononNumberPower (1 / 2)
      (originalFiberNumberInput b (fiberTrialFormInput b P g F D hD)) =
        numberHalfMap (fiberTrialNumberProjection b P g F) := by
  have hi : (originalFiberNumberInput b (fiberTrialFormInput b P g F D hD)).val =
      numberDomainEmbedding (1 / 2) (by norm_num) (fiberTrialNumberProjection b P g F) := by
    rw [fiberTrialNumberProjection_embedding b P g (L1.integrable_coeFn F)]
    change fiberTrialProjectionL1 b P g (electronNumberGraphInclusionL1 F) = _
    rw [fiberTrialProjectionL1_apply]
    exact fiberTrialProjection_congr b P g (electronNumberGraphInclusionL1_ae F)
  exact congrArg (Spatial.Bosons.phononNumberPower (1 / 2)) (Subtype.ext hi)

private theorem inner_integral_first_number
    {F : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace} (hF : Integrable F)
    (v : Spatial.Bosons.BosonicFockSpace) :
    ⟪∫ x, F x, v⟫_ℂ = ∫ x, ⟪F x, v⟫_ℂ := by
  rw [← inner_conj_symm, ← integral_inner hF, ← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => inner_conj_symm _ _)

/-- The exact polarized number pairing, with absolute integrability inherited
from the original complete graph norms. -/
theorem fiberTrialNumberProjection_number_pairing
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    {F G : Spatial.EuclideanSpace3 → PhononNumberFormGraph} (hF : Integrable F) (hG : Integrable G) :
    ⟪numberHalfMap (fiberTrialNumberProjection b P g F),
      numberHalfMap (fiberTrialNumberProjection b P g G)⟫_ℂ =
      ∫ x, ∫ z, ⟪numberHalfMap (fiberTrialNumberIntegrand b P g F x),
        numberHalfMap (fiberTrialNumberIntegrand b P g G z)⟫_ℂ := by
  have hNF := numberHalfMap.integrable_comp (fiberTrialNumberIntegrand_integrable b P g hF)
  have hNG := numberHalfMap.integrable_comp (fiberTrialNumberIntegrand_integrable b P g hG)
  rw [fiberTrialNumberProjection, fiberTrialNumberProjection,
    ← numberHalfMap.integral_comp_comm (fiberTrialNumberIntegrand_integrable b P g hF),
    ← numberHalfMap.integral_comp_comm (fiberTrialNumberIntegrand_integrable b P g hG),
    inner_integral_first_number hNF]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => (integral_inner hNG _).symm)

end Spatial
