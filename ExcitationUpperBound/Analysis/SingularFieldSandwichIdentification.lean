import ExcitationUpperBound.Analysis.SingularFieldSandwichLimit
import StrongCoupling.Spatial.Energy.WeightedFullSpaceSingularLimit

/-! The strong singular sandwich represents the existing original
full-space singular field form. Equality follows from literal cutoff
identities and uniqueness of the already proved norm limits. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators
variable {I : Type*}
local notation "NG" => PhysicalNumberWeightedDomain
  (volume : Measure Spatial.EuclideanSpace3) Spatial.Bosons.Sector (1/2) (by norm_num)
variable (m : ∀ n, Spatial.Bosons.Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

theorem transformedTranslatedAnnihilation_identity_zero (g : Spatial.Bosons.OneBoson) :
    transformedTranslatedAnnihilation m hm hr hb hp (ContinuousLinearMap.id ℂ Spatial.Bosons.OneBoson) 0 g =
      configurationWeightedTranslatedAnnihilation m hm hr hb hp g := by
  unfold transformedTranslatedAnnihilation configurationWeightedTranslatedAnnihilation
  apply configurationWeightedFullAnnihilation_congr_family
  filter_upwards [] with x
  simp only [transformedTranslatedSmearing, add_zero, ContinuousLinearMap.id_apply]

theorem transformedTranslatedCreation_identity_zero (g : Spatial.Bosons.OneBoson) :
    transformedTranslatedCreation m hm hr hb hp (ContinuousLinearMap.id ℂ Spatial.Bosons.OneBoson) 0 g =
      configurationWeightedTranslatedCreation m hm hr hb hp g := by
  unfold transformedTranslatedCreation configurationWeightedTranslatedCreation
  apply configurationWeightedFullCreation_congr_family
  filter_upwards [] with x
  simp only [transformedTranslatedSmearing, add_zero, ContinuousLinearMap.id_apply]

theorem transformedSmoothedField_original_pairing
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1) (g : Spatial.Bosons.OneBoson) (v u : NG) :
    ⟪(show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from v).val,
      transformedSmoothedField m hm hr hb hp (ContinuousLinearMap.id ℂ Spatial.Bosons.OneBoson) 0 b T S g u⟫_ℂ =
    ⟪Spatial.Bosons.freeFormDomainInclusion (electronSobolevFreeFormInput b T v),
      configurationWeightedTranslatedAnnihilation m hm hr hb hp g
        (freeFormNumberMap (electronSobolevFreeFormInput b S u)) +
      configurationWeightedTranslatedCreation m hm hr hb hp g
        (freeFormNumberMap (electronSobolevFreeFormInput b S u))⟫_ℂ := by
  change ⟪(show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from v).val,
    transformedSmoothedAnnihilation m hm hr hb hp (ContinuousLinearMap.id ℂ Spatial.Bosons.OneBoson) 0 b T S g u +
      transformedSmoothedCreation m hm hr hb hp (ContinuousLinearMap.id ℂ Spatial.Bosons.OneBoson) 0 b T S g u⟫_ℂ = _
  rw [inner_add_right, transformedSmoothedAnnihilation_pairing,
    transformedSmoothedCreation_pairing, transformedAnnihilationForm_apply,
    transformedCreationForm_apply, transformedTranslatedAnnihilation_identity_zero,
    transformedTranslatedCreation_identity_zero, inner_add_right]

theorem alphaFullOriginalMap_graphInput (α : ℝ) (hα : 1 ≤ α) (q : Spatial.Bosons.FreeFormDomain) :
    alphaFullToFreeForm α hα (alphaFullFormGraphInput α (by linarith) q) = q := by
  change (alphaFullFormGraphEquiv α (by linarith)).symm
    ((alphaFullFormGraphEquiv α (by linarith)) q) = q
  exact (alphaFullFormGraphEquiv α (by linarith)).symm_apply_apply q

theorem alphaFullPhysicalInclusion_graphInput (α : ℝ) (hα : 1 ≤ α) (q : Spatial.Bosons.FreeFormDomain) :
    alphaFullPhysicalInclusion α (alphaFullFormGraphInput α (by linarith) q) =
      Spatial.Bosons.freeFormDomainInclusion q := by
  rw [← alphaFullToFreeForm_ambient α hα, alphaFullOriginalMap_graphInput]

theorem alphaFullNumberMap_graphInput (α : ℝ) (hα : 1 ≤ α) (q : Spatial.Bosons.FreeFormDomain) :
    alphaFullNumberMap α hα (alphaFullFormGraphInput α (by linarith) q) =
      freeFormNumberMap q := by
  change freeFormNumberMap (alphaFullToFreeForm α hα (alphaFullFormGraphInput α (by linarith) q)) = _
  rw [alphaFullOriginalMap_graphInput]

theorem cutoffFieldSandwich_original_form
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1)
    (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (ℓ : PositiveCutoff) (v u : NG) :
    weightedFullAlphaCutoffHermitianForm m hm hr hb hp α hα c ℓ
      (alphaFullFormGraphInput α (by linarith) (electronSobolevFreeFormInput b T v))
      (alphaFullFormGraphInput α (by linarith) (electronSobolevFreeFormInput b S u)) =
    ((α⁻¹ : ℝ) : ℂ) *
      ⟪(show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from v).val,
        cutoffFieldSandwich m hm hr hb hp (ContinuousLinearMap.id ℂ Spatial.Bosons.OneBoson) 0 b T S c ℓ u⟫_ℂ := by
  rw [weightedFullAlphaCutoffHermitianForm_apply,
    alphaFullPhysicalInclusion_graphInput α hα,
    alphaFullNumberMap_graphInput,
    ← transformedSmoothedField_original_pairing]
  rfl

/-- Exact identification with the existing singular physical field form,
including the original coupling normalization α⁻¹. -/
theorem singularFieldSandwich_original_form
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (T S : Spatial.OnePhonon →L[ℂ] SobolevWeakSpace 1)
    (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (v u : NG) :
    weightedFullAlphaSingularHermitianForm m hm hr hb hp α hα c
      (alphaFullFormGraphInput α (by linarith) (electronSobolevFreeFormInput b T v))
      (alphaFullFormGraphInput α (by linarith) (electronSobolevFreeFormInput b S u)) =
    ((α⁻¹ : ℝ) : ℂ) *
      ⟪(show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from v).val,
        singularFieldSandwich m hm hr hb hp (ContinuousLinearMap.id ℂ Spatial.Bosons.OneBoson) 0 b T S c u⟫_ℂ := by
  let Q := alphaFullFormGraphInput α (by linarith) (electronSobolevFreeFormInput b T v)
  let U := alphaFullFormGraphInput α (by linarith) (electronSobolevFreeFormInput b S u)
  have heval : Continuous (fun B : BoundedForm (AlphaFullFormDomain α) => B Q U) :=
    ((ContinuousLinearMap.apply ℂ ℂ U).comp
      (ContinuousLinearMap.apply' (AlphaFullFormDomain α →L[ℂ] ℂ) (starRingEnd ℂ) Q)).continuous
  have hleft := (heval.tendsto _).comp
    (weightedFullAlphaSingularHermitianForm_tendsto m hm hr hb hp α hα c)
  have hright := (singularFieldSandwich_pairing_tendsto m hm hr hb hp
    (ContinuousLinearMap.id ℂ Spatial.Bosons.OneBoson) 0 b T S c u
    (show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from v).val).const_mul ((α⁻¹ : ℝ) : ℂ)
  have heq : (fun ℓ : PositiveCutoff => weightedFullAlphaCutoffHermitianForm m hm hr hb hp α hα c ℓ Q U) =
      (fun ℓ => ((α⁻¹ : ℝ) : ℂ) *
        ⟪(show (Spatial.Bosons.physicalShiftedNumberPower (1/2)).domain from v).val,
          cutoffFieldSandwich m hm hr hb hp (ContinuousLinearMap.id ℂ Spatial.Bosons.OneBoson) 0 b T S c ℓ u⟫_ℂ) := by
    funext ℓ
    exact cutoffFieldSandwich_original_form m hm hr hb hp b T S α hα c ℓ v u
  change Tendsto (fun ℓ : PositiveCutoff => weightedFullAlphaCutoffHermitianForm m hm hr hb hp α hα c ℓ Q U)
    atTop (𝓝 (weightedFullAlphaSingularHermitianForm m hm hr hb hp α hα c Q U)) at hleft
  rw [heq] at hleft
  exact tendsto_nhds_unique hleft hright

end Spatial.Analysis
