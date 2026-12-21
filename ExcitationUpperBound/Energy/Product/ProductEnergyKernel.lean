import ExcitationUpperBound.Trial.ContractedFieldIntegral
import ExcitationUpperBound.Trial.Gram.LeadingGramIdentity
import ExcitationUpperBound.Fock.Number.NumberWeightedFieldMaps

/-! The literal contracted energy kernel of the uncorrected physical trial.
All terms use the existing original number and field operators. -/

noncomputable section

namespace Spatial

open Analysis Bosons
open scoped InnerProductSpace

/-- The actual centered product-energy integrand after electron contraction. -/
def pekarProductEnergyKernel {J : Type*} (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (Γ : PhononNumberGraph) (y : Spatial.EuclideanSpace3) : ℂ :=
  ((α⁻¹^2 : ℝ):ℂ)*pekarElectronAutocorrelation y*
    pekarPhysicalWeylPairing b α P y (numberDomainNumber Γ) (numberDomainEmbedding 1 zero_le_one Γ) +
  ((α⁻¹ : ℝ):ℂ)*pekarPhysicalWeylPairing b α P y
    (ordinaryFieldHalfMap (pekarDressedContractedField α P y) (numberGraphFormInclusion Γ))
    (numberDomainEmbedding 1 zero_le_one Γ)

/-- The leading Gaussian energy density, with the actual number energy and
the translation-vacuum quadratic coefficient. -/
def pekarProductEnergyGaussian (α : ℝ) (Γ : PhononNumberGraph) (y : Spatial.EuclideanSpace3) : ℝ :=
  Real.exp (-pekarGaussianCoefficient*α^2*‖y‖^2)*
    (α⁻¹^2*‖numberHalfMap (numberGraphFormInclusion Γ)‖^2-
      pekarGaussianCoefficient*‖y‖^2*‖numberDomainEmbedding 1 zero_le_one Γ‖^2)

/-- The same physical coefficients with relative phase and Fock translation frozen. -/
def pekarProductFrozenEnergyKernel (α : ℝ) (P : Spatial.EuclideanSpace3)
    (Γ : PhononNumberGraph) (y : Spatial.EuclideanSpace3) : ℂ :=
  ((α⁻¹^2 : ℝ):ℂ)*pekarElectronAutocorrelation y*
    ⟪numberDomainNumber Γ,Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)
      (numberDomainEmbedding 1 zero_le_one Γ)⟫_ℂ +
  ((α⁻¹ : ℝ):ℂ)*⟪ordinaryFieldHalfMap (pekarDressedContractedField α P y)
    (numberGraphFormInclusion Γ),Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y)
      (numberDomainEmbedding 1 zero_le_one Γ)⟫_ℂ

end Spatial
