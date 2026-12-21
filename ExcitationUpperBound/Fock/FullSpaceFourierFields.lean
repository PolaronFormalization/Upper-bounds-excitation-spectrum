import ExcitationUpperBound.Fock.FourierFieldCompatibility
import StrongCoupling.Spatial.Interaction.GrossTransform.TransformedForm

/-! The actual Fock Fourier transform lifted to electron-dependent states
and their original number graph, with finite-smearing annihilator covariance. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis SpatialInteraction.GrossTransform
variable {J : Type*}

private theorem amplifiedFourier_inverse (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (u : Spatial.Bosons.ElectronPhononSpace) :
    amplify volume (fockPhysicalFourier b).symm.toContinuousLinearEquiv.toContinuousLinearMap
      (amplify volume (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap u) = u := by
  apply Lp.ext
  filter_upwards [amplify_ae volume (fockPhysicalFourier b).symm.toContinuousLinearEquiv.toContinuousLinearMap
      (amplify volume (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap u),
    amplify_ae volume (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap u] with x hi hf
  rw [hi,hf]
  exact (fockPhysicalFourier b).symm_apply_apply (u x)

private theorem amplifiedFourier_right_inverse (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (u : Spatial.Bosons.ElectronPhononSpace) :
    amplify volume (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap
      (amplify volume (fockPhysicalFourier b).symm.toContinuousLinearEquiv.toContinuousLinearMap u) = u := by
  apply Lp.ext
  filter_upwards [amplify_ae volume (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap
      (amplify volume (fockPhysicalFourier b).symm.toContinuousLinearEquiv.toContinuousLinearMap u),
    amplify_ae volume (fockPhysicalFourier b).symm.toContinuousLinearEquiv.toContinuousLinearMap u] with x hf hi
  rw [hf,hi]
  exact (fockPhysicalFourier b).apply_symm_apply (u x)

/-- Pointwise original Fock Fourier, keeping the electron variable fixed. -/
def fullSpaceFockFourier (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) : Spatial.Bosons.ElectronPhononSpace ≃ₗᵢ[ℂ] Spatial.Bosons.ElectronPhononSpace where
  toLinearEquiv := {
    toLinearMap := (amplify volume (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap
    invFun := amplify volume (fockPhysicalFourier b).symm.toContinuousLinearEquiv.toContinuousLinearMap
    left_inv := amplifiedFourier_inverse b
    right_inv := amplifiedFourier_right_inverse b }
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [l2_norm_sq (𝕜 := ℂ),l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [amplify_ae volume (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap u] with x hx
    change ‖(amplify volume (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap u) x‖^2 = ‖u x‖^2
    rw [hx]
    exact congrArg (fun r : ℝ => r^2) ((fockPhysicalFourier b).norm_map (u x))

theorem fullSpaceFockFourier_ae (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (u : Spatial.Bosons.ElectronPhononSpace) :
    fullSpaceFockFourier b u =ᵐ[volume] fun x => fockPhysicalFourier b (u x) :=
  amplify_ae volume (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap u

/-- Existing number graph Fourier applied pointwise through the existing
Bochner graph unitary. No additional number-domain assumption is imposed. -/
def fullSpaceFockFourierNumberMap (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) :
    FiberPhysicalRoot →L[ℂ] FiberPhysicalRoot :=
  (physicalNumberGraphBochnerUnitary (1/2) (by norm_num)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((amplify volume (secondQuantizationNumberGraph b physicalFourierUnitary).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (physicalNumberGraphBochnerUnitary (1/2) (by norm_num)).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem fullSpaceFockFourierNumberMap_representative (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (u : FiberPhysicalRoot) :
    fiberRootRepresentative (fullSpaceFockFourierNumberMap b u) =
      amplify volume (secondQuantizationNumberGraph b physicalFourierUnitary).toContinuousLinearEquiv.toContinuousLinearMap
        (fiberRootRepresentative u) :=
  (physicalNumberGraphBochnerUnitary (1/2) (by norm_num)).symm_apply_apply _

private theorem fourierNumberGraph_inclusion (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (v : FiberRootDomain) :
    numberDomainInclusion Spatial.Bosons.Sector (1/2) (by norm_num) (secondQuantizationNumberGraph b physicalFourierUnitary v) =
      fockPhysicalFourier b (numberDomainInclusion Spatial.Bosons.Sector (1/2) (by norm_num) v) := by
  rw [← grossFormRoot_ordinary_ambient,secondQuantizationNumberGraph_embedding,
    grossFormRoot_ordinary_ambient]
  rfl

/-- The graph map is the actual Fourier map on ambient electron/Fock vectors. -/
theorem fullSpaceFockFourierNumberMap_ambient (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (u : FiberPhysicalRoot) :
    (fiberPhysicalRootInput (fullSpaceFockFourierNumberMap b u)).val =
      fullSpaceFockFourier b (fiberPhysicalRootInput u).val := by
  have hr : fiberRootRepresentative (fullSpaceFockFourierNumberMap b u) =ᵐ[volume]
      fun x => secondQuantizationNumberGraph b physicalFourierUnitary (fiberRootRepresentative u x) := by
    rw [fullSpaceFockFourierNumberMap_representative]
    exact amplify_ae volume _ _
  apply Lp.ext
  filter_upwards [fiberRootRepresentative_ambient (fullSpaceFockFourierNumberMap b u),
    fiberRootRepresentative_ambient u,hr,fullSpaceFockFourier_ae b (fiberPhysicalRootInput u).val] with x hn ho ht hf
  rw [← hn,ht,fourierNumberGraph_inclusion,hf,ho]

private theorem unitTranslatedAnnihilation_fourier (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (g : Spatial.Bosons.OneBoson) (x : Spatial.EuclideanSpace3) (v : FiberRootDomain) :
    fockPhysicalFourier b (configurationWeightedAnnihilationHalfMap unitConfigurationWeight
      unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation (lpTranslation 2 x g) v) =
      fiberOrdinaryAnnihilator (phaseAt (physicalFourierUnitary g) x)
        (secondQuantizationNumberGraph b physicalFourierUnitary v) := by
  have h := unitConfigurationAnnihilation_fourier b (lpTranslation 2 x g) v
  rw [physicalFourier_lpTranslation_phaseAt] at h
  have he : Spatial.Bosons.ordinaryAnnihilationRootInput (phaseAt (physicalFourierUnitary g) x)
      (numberHalfWeightedInput (secondQuantizationNumberGraph b physicalFourierUnitary v)) =
      Spatial.Bosons.ordinaryAnnihilationRootInput (phaseAt (physicalFourierUnitary g) x)
        (fiberOrdinaryRootInputUnshifted (secondQuantizationNumberGraph b physicalFourierUnitary v)) := by
    apply Subtype.ext
    exact numberDomainEmbedding_apply (1/2) (by norm_num) _
  rw [he] at h
  exact h

/-- Whole physical number-domain covariance of the actual spatial annihilator
with the legacy phase-field annihilator. The smearing is Fourier transformed,
not replaced by the legacy unit cutoff. -/
theorem fullSpaceFockFourier_translatedAnnihilation (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (g : Spatial.Bosons.OneBoson) (u : FiberPhysicalRoot) :
    fullSpaceFockFourier b (configurationWeightedTranslatedAnnihilation unitConfigurationWeight
      unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation g u) =
      commutatorPhaseAnnihilatorMap (physicalFourierUnitary g) (fullSpaceFockFourierNumberMap b u) := by
  have ha : configurationWeightedTranslatedAnnihilation unitConfigurationWeight
      unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation g u =ᵐ[volume]
      fun x => configurationWeightedAnnihilationHalfMap unitConfigurationWeight
        unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
        unitConfigurationWeight_bound unitConfigurationWeight_permutation (lpTranslation 2 x g)
        (fiberRootRepresentative u x) := by
    unfold configurationWeightedTranslatedAnnihilation
    exact configurationWeightedFullAnnihilation_ae _ _ _ _ _ _ _ _ _
  have hr : fiberRootRepresentative (fullSpaceFockFourierNumberMap b u) =ᵐ[volume]
      fun x => secondQuantizationNumberGraph b physicalFourierUnitary (fiberRootRepresentative u x) := by
    rw [fullSpaceFockFourierNumberMap_representative]
    exact amplify_ae volume _ _
  apply Lp.ext
  filter_upwards [fullSpaceFockFourier_ae b _,ha,hr,
    grossFormAnnihilator_ae (physicalFourierUnitary g) (fullSpaceFockFourierNumberMap b u)] with x hf ha hr hg
  rw [hf,ha,hg,hr]
  exact unitTranslatedAnnihilation_fourier b g x (fiberRootRepresentative u x)

end Spatial.Bosons
