import ExcitationUpperBound.Fock.FiniteParticle.FiniteParticleBounds
import StrongCoupling.Spatial.Fourier.PhononMomentum
import StrongCoupling.Spatial.Fourier.TensorUnitaries
import Mathlib.Analysis.Calculus.Deriv.Mul
import ExcitationUpperBound.Analysis.LpTranslations

/-! Differentiating physical translations of finite-particle creator states.
The original number graph and physical translation unitary are used throughout. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
open Filter
open scoped Topology InnerProductSpace
namespace Spatial.Bosons
open Spatial.Analysis
variable {J : Type*}

theorem ordinaryCreationParameterMap_norm_le (u : PhononNumberFormGraph) :
    ‖ordinaryCreationParameterMap u‖ ≤ ‖u‖ := by
  unfold ordinaryCreationParameterMap
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg u) _

theorem ordinaryCreationHalfMap_norm_le (f : Spatial.Bosons.OneBoson) : ‖ordinaryCreationHalfMap f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro u
  have h := (ordinaryCreationParameterMap u).le_opNorm f
  change ‖ordinaryCreationHalfMap f u‖ ≤ _ at h
  exact h.trans ((mul_le_mul_of_nonneg_right (ordinaryCreationParameterMap_norm_le u)
    (norm_nonneg f)).trans_eq (mul_comm _ _))

private def ordinaryCreationOperatorLinear :
    Spatial.Bosons.OneBoson →ₗ[ℂ] (PhononNumberFormGraph →L[ℂ] Spatial.Bosons.BosonicFockSpace) where
  toFun := ordinaryCreationHalfMap
  map_add' f g := by
    apply ContinuousLinearMap.ext
    intro u
    exact (ordinaryCreationParameterMap u).map_add f g
  map_smul' a f := by
    apply ContinuousLinearMap.ext
    intro u
    exact (ordinaryCreationParameterMap u).map_smul a f

/-- The ordinary creator depends boundedly and linearly on its smearing. -/
def ordinaryCreationOperator :
    Spatial.Bosons.OneBoson →L[ℂ] (PhononNumberFormGraph →L[ℂ] Spatial.Bosons.BosonicFockSpace) := by
  let L : Spatial.Bosons.OneBoson →ₗ[ℂ] (PhononNumberFormGraph →L[ℂ] Spatial.Bosons.BosonicFockSpace) := ordinaryCreationOperatorLinear
  refine LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ) (E := Spatial.Bosons.OneBoson)
    (F := PhononNumberFormGraph →L[ℂ] Spatial.Bosons.BosonicFockSpace) L 1 ?_
  intro f
  change ‖ordinaryCreationHalfMap f‖ ≤ 1 * ‖f‖
  simpa only [one_mul] using ordinaryCreationHalfMap_norm_le f

@[simp] theorem ordinaryCreationOperator_apply (f : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    ordinaryCreationOperator f u = ordinaryCreationHalfMap f u := rfl

def ordinaryCreationRealOperator :
    Spatial.Bosons.OneBoson →L[ℝ] (PhononNumberFormGraph →L[ℝ] Spatial.Bosons.BosonicFockSpace) :=
  (ContinuousLinearMap.restrictScalarsL ℂ PhononNumberFormGraph Spatial.Bosons.BosonicFockSpace ℝ ℝ).comp
    (ordinaryCreationOperator.restrictScalars ℝ)

@[simp] theorem ordinaryCreationRealOperator_apply (f : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    ordinaryCreationRealOperator f u = ordinaryCreationHalfMap f u := rfl

theorem HasParticleNumberAtMost.fockTranslation (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    {m : ℕ} {u : Spatial.Bosons.BosonicFockSpace} (hu : HasParticleNumberAtMost m u)
    (y : Spatial.EuclideanSpace3) : HasParticleNumberAtMost m (fockTranslation b y u) := by
  intro n hn
  rw [fockTranslation_sector, hu n hn, map_zero]

theorem numberCutoffFormLift_finiteParticle (m : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector)
    (hv : HasParticleNumberAtMost m v.val) :
    numberCutoffFormLift m v.val = finiteParticleNumberFormGraph v := by
  rw [← finiteParticleNumberFormGraph_embedding v]
  exact numberCutoffFormLift_of_cutoff m _
    (by simpa only [finiteParticleNumberFormGraph_embedding] using hv.cutoff)

theorem numberCutoffFormLift_translation (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (m : ℕ) (v : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (hv : HasParticleNumberAtMost m v.val)
    (y : Spatial.EuclideanSpace3) :
    numberCutoffFormLift m (fockTranslation b y v.val) =
      secondQuantizationNumberGraph b (oneBosonTranslation y) (finiteParticleNumberFormGraph v) := by
  apply Subtype.ext
  have he := secondQuantizationNumberGraph_embedding b (oneBosonTranslation y)
    (finiteParticleNumberFormGraph v)
  rw [finiteParticleNumberFormGraph_embedding] at he
  have hl := numberCutoffFormLift_embedding m (fockTranslation b y v.val)
  rw [(hv.fockTranslation b y).cutoff] at hl
  exact (numberDomainEmbedding_apply (1/2) (by norm_num) _).symm.trans
    (hl.trans (he.symm.trans (numberDomainEmbedding_apply (1/2) (by norm_num) _)))

/-- A physical creator obeys the product rule under physical translations on
finite-particle vectors. No preassigned momentum action is assumed. -/
theorem finiteParticleCreation_translation_hasDerivAt
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (j : Fin 3) (f h : Spatial.Bosons.OneBoson)
    (hf : HasDerivAt (fun t : ℝ => oneBosonTranslation
      (t • EuclideanSpace.single j (1 : ℝ)) f) h 0)
    (v w : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) (m : ℕ)
    (hv : HasParticleNumberAtMost m v.val) (hw : HasParticleNumberAtMost m w.val)
    (hvw : HasDerivAt (fun t : ℝ => fockTranslation b
      (t • EuclideanSpace.single j (1 : ℝ)) v.val) w.val 0) :
    HasDerivAt (fun t : ℝ => fockTranslation b (t • EuclideanSpace.single j (1 : ℝ))
      (finiteParticleCreation f v).val)
      ((finiteParticleCreation h v).val + (finiteParticleCreation f w).val) 0 := by
  have hc := ordinaryCreationRealOperator.hasFDerivAt.comp_hasDerivAt 0 hf
  have hg := (numberCutoffFormLift m).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt 0 hvw
  have hproduct := hc.clm_apply hg
  have hfun (t : ℝ) : ordinaryCreationRealOperator
      (oneBosonTranslation (t • EuclideanSpace.single j (1 : ℝ)) f)
      (numberCutoffFormLift m (fockTranslation b (t • EuclideanSpace.single j (1 : ℝ)) v.val)) =
      fockTranslation b (t • EuclideanSpace.single j (1 : ℝ)) (finiteParticleCreation f v).val := by
    rw [ordinaryCreationRealOperator_apply, numberCutoffFormLift_translation b m v hv]
    rw [finiteParticleCreation_form_value]
    exact (secondQuantization_creation b _ f (finiteParticleNumberFormGraph v)).symm
  have hzero : oneBosonTranslation 0 f=f := by
    exact Spatial.Analysis.lpTranslation_zero 2 f
  change HasDerivAt (fun t : ℝ => ordinaryCreationRealOperator
      (oneBosonTranslation (t • EuclideanSpace.single j (1 : ℝ)) f)
      (numberCutoffFormLift m (fockTranslation b (t • EuclideanSpace.single j (1 : ℝ)) v.val)))
    (ordinaryCreationHalfMap h (numberCutoffFormLift m
      (fockTranslation b (0 • EuclideanSpace.single j (1 : ℝ)) v.val)) +
      ordinaryCreationHalfMap (oneBosonTranslation (0 • EuclideanSpace.single j (1 : ℝ)) f)
        (numberCutoffFormLift m w.val)) 0 at hproduct
  simp only [hfun, zero_smul, fockTranslation_zero, LinearIsometryEquiv.coe_refl,
    id_eq, hzero, numberCutoffFormLift_finiteParticle m v hv,
    numberCutoffFormLift_finiteParticle m w hw] at hproduct
  have hvv : ordinaryCreationHalfMap h (finiteParticleNumberFormGraph v) =
      (finiteParticleCreation h v).val := (finiteParticleCreation_form_value h v).symm
  have hww : ordinaryCreationHalfMap f (finiteParticleNumberFormGraph w) =
      (finiteParticleCreation f w).val := (finiteParticleCreation_form_value f w).symm
  rw [hvv,hww] at hproduct
  exact hproduct

end Spatial.Bosons
