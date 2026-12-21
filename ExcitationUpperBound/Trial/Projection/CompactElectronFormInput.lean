import ExcitationUpperBound.Analysis.BochnerTranslationNaturality
import ExcitationUpperBound.Trial.Projection.FiberProjectionFormDomain

/-!
# Compact electron sections in the physical fiber form domain

Compactly supported weak H¹ functions with values in the complete
number-form graph produce actual vectors in the original joint momentum
and number domain. All Bochner integrability and derivative conditions
are consequences of these concrete regularity properties.
-/

noncomputable section
set_option autoImplicit false

namespace Spatial

open MeasureTheory Filter Bosons Analysis

variable {I J : Type*}

/-- The original compact electron section viewed in Bochner L¹. -/
def compactElectronNumberSectionL1
    (G : ResidualElectronSobolevSpace PhononNumberFormGraph) (R : ℝ) :
    IntegrableElectronNumberGraph :=
  ballL2ToL1 (R + 1) (G.val (SobolevMultiIndex.zero 1))

/-- The actual weak derivative, restricted to the same auxiliary ball. -/
def compactElectronNumberDerivativeL1
    (G : ResidualElectronSobolevSpace PhononNumberFormGraph) (R : ℝ) (j : Fin 3) :
    IntegrableElectronPhononSpace :=
  electronNumberGraphInclusionL1 (ballL2ToL1 (R + 1) (G.val (sobolevFirstIndex j)))

theorem compactElectronNumberSectionL1_ae
    (G : ResidualElectronSobolevSpace PhononNumberFormGraph) (R : ℝ)
    (hG : ∀ᵐ x ∂volume, R < ‖x‖ → G.val (SobolevMultiIndex.zero 1) x = 0) :
    compactElectronNumberSectionL1 G R =ᵐ[volume] G.val (SobolevMultiIndex.zero 1) :=
  ballL2ToL1_ae_of_support (by linarith : R ≤ R + 1) _ hG

theorem compactElectronNumberSectionL1_translation_hasDerivAt
    (bN : HilbertBasis I ℂ PhononNumberFormGraph)
    (G : ResidualElectronSobolevSpace PhononNumberFormGraph) (R : ℝ)
    (hG : ∀ᵐ x ∂volume, R < ‖x‖ → G.val (SobolevMultiIndex.zero 1) x = 0)
    (j : Fin 3) :
    HasDerivAt (fun t : ℝ => electronTranslationL1
      (t • EuclideanSpace.single j (1 : ℝ))
      (electronNumberGraphInclusionL1 (compactElectronNumberSectionL1 G R)))
      (compactElectronNumberDerivativeL1 G R j) 0 :=
  bochnerTranslationL1_hasDerivAt_map (numberDomainEmbedding (1 / 2) (by norm_num))
    (momentumAxis j) _ _ (compactResidualElectron_translation_hasDerivAt bN G R hG j)

/-- The physical fiber projection of the actual compact vector section. -/
def compactElectronFiberFormInput
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bN : HilbertBasis I ℂ PhononNumberFormGraph)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (G : ResidualElectronSobolevSpace PhononNumberFormGraph) (R : ℝ)
    (hG : ∀ᵐ x ∂volume, R < ‖x‖ → G.val (SobolevMultiIndex.zero 1) x = 0) :
    (jointMomentumNumber b).domain :=
  fiberTrialFormInput b P g (compactElectronNumberSectionL1 G R)
    (compactElectronNumberDerivativeL1 G R)
    (compactElectronNumberSectionL1_translation_hasDerivAt bN G R hG)

theorem compactElectronFiberFormInput_val
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bN : HilbertBasis I ℂ PhononNumberFormGraph)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (G : ResidualElectronSobolevSpace PhononNumberFormGraph) (R : ℝ)
    (hG : ∀ᵐ x ∂volume, R < ‖x‖ → G.val (SobolevMultiIndex.zero 1) x = 0) :
    (compactElectronFiberFormInput b bN P g G R hG).val =
      fiberTrialProjection b P g (fun x => numberDomainEmbedding (1 / 2) (by norm_num)
        (G.val (SobolevMultiIndex.zero 1) x)) := by
  change fiberTrialProjectionL1 b P g
    (electronNumberGraphInclusionL1 (compactElectronNumberSectionL1 G R)) = _
  rw [fiberTrialProjectionL1_apply]
  apply fiberTrialProjection_congr
  filter_upwards [electronNumberGraphInclusionL1_ae (compactElectronNumberSectionL1 G R),
    compactElectronNumberSectionL1_ae G R hG] with x hi hx
  rw [hi, hx]

end Spatial
