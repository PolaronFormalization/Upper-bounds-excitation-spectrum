import ExcitationUpperBound.Pekar.PhysicalResidualDensityField
import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffRieszPairing
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- The original physical weak-graph density has the same literal cutoff
pairing as the scalar Riesz density, with no product-state hypothesis. -/
theorem pekarPhysicalDensityField_cutoff_pairing {I R : Type*} [Countable I]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    (b : HilbertBasis I ℂ R) (G : ResidualElectronSobolevSpace R)
    (η : Spatial.OnePhonon) (Λ : ℝ) (hΛ : 0 < Λ)
    (hη : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      ((‖k‖⁻¹ : ℝ) : ℂ) * physicalFourierUnitary η k =
        (SpatialInteraction.Model.cutoff 1 Λ k : ℂ) * physicalFourierUnitary η k) :
    inner ℂ (pekarPhysicalResidualDensityField b G) η =
      ∫ x, ((‖G.val (SobolevMultiIndex.zero 1) x‖ ^ 2 : ℝ) : ℂ) *
        inner ℂ (lpTranslation 2 x (physicalInverseNormCutoffSmearing
          (dilationAmplitude (2 * Real.pi)) Λ hΛ)) η := by
  obtain ⟨h1, h3, he⟩ := pekarPhysicalResidualDensityField_eq_riesz b G
  rw [he]
  have h := rieszRealDensity_inner_eq_cutoffPacketPotential
    (residualElectronDensity (G.val (SobolevMultiIndex.zero 1))) h1 h3
    Λ hΛ (physicalFourierUnitary η) hη
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h.trans (integral_congr_ae (Filter.Eventually.of_forall (fun x => by
    dsimp only
    rw [pekarCutoffSmearing_inner]
    rfl)))

end Spatial.Analysis
