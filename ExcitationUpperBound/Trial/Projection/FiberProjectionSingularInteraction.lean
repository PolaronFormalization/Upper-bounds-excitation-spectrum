import ExcitationUpperBound.Trial.Projection.FiberProjectionFieldAction
import ExcitationUpperBound.Trial.Projection.FiberProjectionFormDomain
import ExcitationUpperBound.Fock.UnitConfigurationCreation
import StrongCoupling.Spatial.Fock.FiberWeyl

/-!
# The projected cutoff integrals converge to the original singular interaction

The auxiliary interaction cutoff is independent of the trial cutoff. Its
relative-coordinate integral is identified at each finite cutoff with the
existing physical graph form. The already proved graph-form norm limit
then identifies its limit with the original singular Hamiltonian interaction.
-/

noncomputable section
set_option autoImplicit false

namespace Spatial

open MeasureTheory Filter Bosons Analysis Operators
open scoped Topology InnerProductSpace

variable {J : Type*}

local notation "cv" => dilationAmplitude (2 * Real.pi)

theorem fiberPhysicalGraphLift_trialNumberProjection
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    {F : Spatial.EuclideanSpace3 → PhononNumberFormGraph} (hF : Integrable F)
    (u : (jointMomentumNumber b).domain)
    (hu : u.val = fiberTrialProjection b P g
      (fun x => numberDomainEmbedding (1 / 2) (by norm_num) (F x))) :
    alphaFiberNumberMap b α hα (fiberPhysicalGraphLift b α hα u) =
      fiberTrialNumberProjection b P g F := by
  apply numberDomainEmbedding_injective (1 / 2) (by norm_num)
  rw [alphaFiberNumberMap_ambient, fiberPhysicalGraphLift_ambient,
    fiberTrialNumberProjection_embedding b P g hF, hu]

/-- The actual relative-coordinate interaction integral at a finite auxiliary cutoff. -/
def projectedFiberCutoffInteraction
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F G : Spatial.EuclideanSpace3 → PhononNumberFormGraph) (ℓ : PositiveCutoff) : ℂ :=
  ((α⁻¹ : ℝ) : ℂ) * ∫ y, ∫ x,
    ⟪numberDomainEmbedding (1 / 2) (by norm_num) (F x),
      relativeFiberTranslation b P g y
        (conjugatedTrialFieldSection g
          (physicalInverseNormCutoffSmearing (-cv) ℓ.val ℓ.property) G (x + y))⟫_ℂ

/-- The displayed cutoff integral is exactly the original physical cutoff form. -/
theorem projectedFiberCutoffInteraction_eq_form
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    {F G : Spatial.EuclideanSpace3 → PhononNumberFormGraph} (hF : Integrable F) (hG : Integrable G)
    (u v : (jointMomentumNumber b).domain)
    (hu : u.val = fiberTrialProjection b P g
      (fun x => numberDomainEmbedding (1 / 2) (by norm_num) (F x)))
    (hv : v.val = fiberTrialProjection b P g
      (fun x => numberDomainEmbedding (1 / 2) (by norm_num) (G x)))
    (ℓ : PositiveCutoff) :
    projectedFiberCutoffInteraction b α P g F G ℓ =
      weightedFiberCutoffHermitianForm unitConfigurationWeight
        unitConfigurationWeight_measurable (r := 1) (by norm_num)
        unitConfigurationWeight_bound unitConfigurationWeight_permutation b α hα (-cv) ℓ
        (fiberPhysicalGraphLift b α hα u) (fiberPhysicalGraphLift b α hα v) := by
  rw [weightedFiberCutoffHermitianForm_apply,
    unitConfigurationAnnihilationHalfMap_eq, unitConfigurationCreationHalfMap_apply,
    fiberPhysicalGraphLift_trialNumberProjection b α hα P g hG v hv,
    fiberPhysicalGraphLift_ambient, hu,
    ← fiberTrialNumberProjection_embedding b P g hF]
  have he (f : Spatial.Bosons.OneBoson) (z : PhononNumberFormGraph) :
      ordinaryAnnihilationHalfMap f z + ordinaryCreationHalfMap f z =
        ordinaryFieldHalfMap f z := rfl
  rw [he, fiberTrialNumberProjection_field_pairing b P g _ hF hG]
  rfl

/-- All positive auxiliary cutoffs converge to the original singular physical
interaction on the unchanged joint momentum and number domain. -/
theorem projectedFiberCutoffInteraction_tendsto
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    {F G : Spatial.EuclideanSpace3 → PhononNumberFormGraph} (hF : Integrable F) (hG : Integrable G)
    (u v : (jointMomentumNumber b).domain)
    (hu : u.val = fiberTrialProjection b P g
      (fun x => numberDomainEmbedding (1 / 2) (by norm_num) (F x)))
    (hv : v.val = fiberTrialProjection b P g
      (fun x => numberDomainEmbedding (1 / 2) (by norm_num) (G x))) :
    Tendsto (projectedFiberCutoffInteraction b α P g F G) atTop
      (𝓝 (fiberInteractionGraphForm b α hα
        (fiberPhysicalGraphLift b α hα u) (fiberPhysicalGraphLift b α hα v))) := by
  have ht := weightedFiberSingularHermitianForm_tendsto unitConfigurationWeight
    unitConfigurationWeight_measurable (r := 1) (by norm_num)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation b
    unitConfigurationWeight_covariance α hα (-cv)
  have hu' := ((ContinuousLinearMap.apply' _ (starRingEnd ℂ)
    (fiberPhysicalGraphLift b α hα u)).continuous.tendsto _).comp ht
  have hv' := ((ContinuousLinearMap.apply ℂ ℂ
    (fiberPhysicalGraphLift b α hα v)).continuous.tendsto _).comp hu'
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply', ContinuousLinearMap.apply_apply,
    ← projectedFiberCutoffInteraction_eq_form b α hα P g hF hG u v hu hv,
    fiberInteractionGraphForm]
    using hv'

end Spatial
