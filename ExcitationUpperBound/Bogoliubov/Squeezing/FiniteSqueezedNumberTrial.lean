import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingMomentumBounds
import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingTrialBounds

/-! The actual finite squeezed coefficient space in the original
number-operator graph, for use by the corrected physical trial map. -/

noncomputable section

namespace Spatial.Bosons

variable {K : Type*} {M q : ℕ}

/-- The same squeezed finite trial, with its proved stronger number domain. -/
def finiteSqueezedNumberTrialMap (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1) (x : Fin q → (Fin M ⊕ K →₀ ℕ)) :
    (Fin q → ℂ) →ₗ[ℂ] PhononNumberGraph where
  toFun v := finiteSqueezedNumberOperatorGraph b d hd (finiteOccupationCoreMap b x v)
  map_add' v w := by
    apply numberDomainEmbedding_injective 1 zero_le_one
    simp only [map_add, finiteSqueezedNumberOperatorGraph_embedding, Submodule.coe_add]
  map_smul' c v := by
    apply numberDomainEmbedding_injective 1 zero_le_one
    simp only [map_smul, finiteSqueezedNumberOperatorGraph_embedding, Submodule.coe_smul,
      RingHom.id_apply]

theorem finiteSqueezedNumberTrialMap_embedding (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1) (x : Fin q → (Fin M ⊕ K →₀ ℕ)) (v : Fin q → ℂ) :
    numberDomainEmbedding 1 zero_le_one (finiteSqueezedNumberTrialMap b d hd x v) =
      numberDomainEmbedding (1/2) (by norm_num) (finiteSqueezedTrialMap b d hd x v) := by
  change numberDomainEmbedding 1 zero_le_one
    (finiteSqueezedNumberOperatorGraph b d hd (finiteOccupationCoreMap b x v)) = _
  rw [finiteSqueezedNumberOperatorGraph_embedding, finiteSqueezedTrialMap_core_value]

theorem finiteSqueezedNumberTrialMap_form (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (d : Fin M → ℝ) (hd : ∀ i, d i < 1) (x : Fin q → (Fin M ⊕ K →₀ ℕ)) (v : Fin q → ℂ) :
    numberGraphFormInclusion (finiteSqueezedNumberTrialMap b d hd x v) =
      finiteSqueezedTrialMap b d hd x v := by
  apply numberFormGraph_embedding_injective
  rw [numberGraphFormInclusion_apply, numberGraphToFormGraph_embedding,
    finiteSqueezedNumberTrialMap_embedding]

end Spatial.Bosons
