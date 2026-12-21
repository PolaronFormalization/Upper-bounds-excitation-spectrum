import ExcitationUpperBound.Trial.Electron.ElectronLocalizationNumberDomain
import StrongCoupling.Spatial.Interaction.GrossTransform.UltravioletForm

/-! Fiberwise covariance needed for finite cutoff interaction localization. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The actual physical root representative of a localized form vector is the
pointwise localized original root representative. -/
theorem electronLocalization_form_rootRepresentative_ae (L : ℝ)
    (y : Spatial.EuclideanSpace3) (u : Spatial.Bosons.FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    fiberRootRepresentative (grossFormRootMap
      (⟨electronLocalization L y u.val, hy⟩ : Spatial.Bosons.FreeFormDomain)) =ᵐ[volume]
      fun x => (electronLocalizationCoefficient L y x : ℂ) •
        fiberRootRepresentative (grossFormRootMap u) x := by
  let uy : Spatial.Bosons.FreeFormDomain := ⟨electronLocalization L y u.val, hy⟩
  have hloc := fiberRootRepresentative_ambient (grossFormRootMap uy)
  have hbase := fiberRootRepresentative_ambient (grossFormRootMap u)
  filter_upwards [hloc, hbase, electronLocalization_ae L y u.val] with x hl hb he
  apply Subtype.ext
  have hvloc : (fiberPhysicalRootInput (grossFormRootMap uy)).val =
      electronLocalization L y u.val := by
    rw [grossFormRootMap_value, freeFormDomainInclusion_apply]
  have hvbase : (fiberPhysicalRootInput (grossFormRootMap u)).val = u.val := by
    rw [grossFormRootMap_value, freeFormDomainInclusion_apply]
  have hl' := hl.trans (congrArg (fun v : Spatial.Bosons.ElectronPhononSpace => v x) hvloc)
  have hb' := hb.trans (congrArg (fun v : Spatial.Bosons.ElectronPhononSpace => v x) hvbase)
  rw [he, ← hb'] at hl'
  have hinc :
      numberDomainInclusion Spatial.Bosons.Sector (1/2 : ℝ) (by norm_num)
        (fiberRootRepresentative (grossFormRootMap uy) x) =
      numberDomainInclusion Spatial.Bosons.Sector (1/2 : ℝ) (by norm_num)
        ((electronLocalizationCoefficient L y x : ℂ) •
          fiberRootRepresentative (grossFormRootMap u) x) := by
    rw [map_smul]
    exact hl'
  simpa only [numberDomainInclusion_apply] using hinc

/-- The creation part of the finite-cutoff field commutes with localization
on the actual original electron-phonon carrier. -/
theorem electronLocalization_form_creator_action (L : ℝ)
    (y : Spatial.EuclideanSpace3) (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    commutatorPhaseCreatorMap f (grossFormRootMap
      (⟨electronLocalization L y u.val, hy⟩ : Spatial.Bosons.FreeFormDomain)) =
      electronLocalization L y (commutatorPhaseCreatorMap f (grossFormRootMap u)) := by
  let uy : Spatial.Bosons.FreeFormDomain := ⟨electronLocalization L y u.val, hy⟩
  let F := phaseAt f
  let hF : AEStronglyMeasurable F
      (volume : Measure Spatial.EuclideanSpace3) :=
    (phaseAt_continuous f).aestronglyMeasurable
  let hM := commutatorPhase_norm_bound f
  have hcreator (v : FiberPhysicalRoot) :
      commutatorPhaseCreatorMap f v = fiberCreatorClass F hF hM v := by
    unfold commutatorPhaseCreatorMap
    rw [← commutatorPhase_kernel]
    change fiberGeneralizedCreator (fiberKernel F hF hM) v = _
    exact fiberCreation_identification_root F hF hM v
  rw [hcreator, hcreator]
  apply Lp.ext
  filter_upwards [fiberCreatorClass_ae F hF hM (grossFormRootMap uy),
    fiberCreatorClass_ae F hF hM (grossFormRootMap u),
    electronLocalization_form_rootRepresentative_ae L y u hy,
    electronLocalization_ae L y (fiberCreatorClass F hF hM (grossFormRootMap u))]
      with x hloc hbase hroot he
  rw [hloc, he, hbase]
  change fiberOrdinaryCreator (F x)
      (fiberRootRepresentative (grossFormRootMap uy) x) =
    (electronLocalizationCoefficient L y x : ℂ) •
      fiberOrdinaryCreator (F x) (fiberRootRepresentative (grossFormRootMap u) x)
  rw [hroot, fiberOrdinaryCreator_smul_vector]

/-- The annihilation part of the finite-cutoff field commutes with localization
on the actual original electron-phonon carrier. -/
theorem electronLocalization_form_annihilator_action (L : ℝ)
    (y : Spatial.EuclideanSpace3) (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    commutatorPhaseAnnihilatorMap f (grossFormRootMap
      (⟨electronLocalization L y u.val, hy⟩ : Spatial.Bosons.FreeFormDomain)) =
      electronLocalization L y (commutatorPhaseAnnihilatorMap f (grossFormRootMap u)) := by
  let uy : Spatial.Bosons.FreeFormDomain := ⟨electronLocalization L y u.val, hy⟩
  let F := phaseAt f
  let hF : AEStronglyMeasurable F
      (volume : Measure Spatial.EuclideanSpace3) :=
    (phaseAt_continuous f).aestronglyMeasurable
  let hM := commutatorPhase_norm_bound f
  have hannihilator (v : FiberPhysicalRoot) :
      commutatorPhaseAnnihilatorMap f v = fiberAnnihilatorClass F hF hM v := by
    unfold commutatorPhaseAnnihilatorMap
    rw [← commutatorPhase_kernel]
    change fiberGeneralizedAnnihilatorMap (fiberKernel F hF hM) v = _
    exact fiberAnnihilationMap_identification_root F hF hM v
  rw [hannihilator, hannihilator]
  apply Lp.ext
  filter_upwards [fiberAnnihilatorClass_ae F hF hM (grossFormRootMap uy),
    fiberAnnihilatorClass_ae F hF hM (grossFormRootMap u),
    electronLocalization_form_rootRepresentative_ae L y u hy,
    electronLocalization_ae L y (fiberAnnihilatorClass F hF hM (grossFormRootMap u))]
      with x hloc hbase hroot he
  rw [hloc, he, hbase]
  change fiberOrdinaryAnnihilator (F x)
      (fiberRootRepresentative (grossFormRootMap uy) x) =
    (electronLocalizationCoefficient L y x : ℂ) •
      fiberOrdinaryAnnihilator (F x) (fiberRootRepresentative (grossFormRootMap u) x)
  rw [hroot, fiberOrdinaryAnnihilator_smul_vector]

/-- The actual original-space finite-cutoff field output commutes with the
electron-localization multiplier. -/
theorem electronLocalization_form_field_action (L : ℝ)
    (y : Spatial.EuclideanSpace3) (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    grossFormFieldMap f (grossFormRootMap
      (⟨electronLocalization L y u.val, hy⟩ : Spatial.Bosons.FreeFormDomain)) =
      electronLocalization L y (grossFormFieldMap f (grossFormRootMap u)) := by
  change commutatorPhaseAnnihilatorMap f (grossFormRootMap
      (⟨electronLocalization L y u.val, hy⟩ : Spatial.Bosons.FreeFormDomain)) +
    commutatorPhaseCreatorMap f (grossFormRootMap
      (⟨electronLocalization L y u.val, hy⟩ : Spatial.Bosons.FreeFormDomain)) = _
  rw [electronLocalization_form_annihilator_action L y f u hy,
    electronLocalization_form_creator_action L y f u hy]
  change electronLocalization L y (commutatorPhaseAnnihilatorMap f (grossFormRootMap u)) +
    electronLocalization L y (commutatorPhaseCreatorMap f (grossFormRootMap u)) =
    electronLocalization L y
      (commutatorPhaseAnnihilatorMap f (grossFormRootMap u) +
        commutatorPhaseCreatorMap f (grossFormRootMap u))
  exact (map_add (electronLocalization L y) _ _).symm

end Spatial.Analysis
