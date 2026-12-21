import ExcitationUpperBound.Pekar.Hessian.ResponseComplexGram
import ExcitationUpperBound.Analysis.HilbertSumBoundedForms
import ExcitationUpperBound.Trial.Electron.ResidualElectronCoordinateIsometry
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace Spatial.Analysis
open Spatial.Bosons
local notation "E" => pekarElectronOrthogonal pekarCenteredMinimizer

private abbrev chosenElectronEnergyNorm :=
  pekarElectronEnergyNormedGroup pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae
private abbrev chosenElectronEnergyInner :=
  pekarElectronEnergyInner pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae
local instance : NormedAddCommGroup E := chosenElectronEnergyNorm
local instance : SeminormedAddCommGroup E := chosenElectronEnergyNorm.toSeminormedAddCommGroup
local instance : Norm E := chosenElectronEnergyNorm.toNorm
local instance : UniformSpace E := chosenElectronEnergyNorm.toMetricSpace.toUniformSpace
local instance : Inner ℂ E := chosenElectronEnergyInner.toInner
local instance : InnerProductSpace ℂ E := chosenElectronEnergyInner
local instance : CompleteSpace E :=
  pekarElectronEnergy_complete pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
    pekarHessianRealProfile_pos pekarHessianRealProfile_ae

/-- SOURCE specified complete electron-Fock energy space: coefficient
families in the ORIGINAL QH1 energy space, along the fixed Fock basis.
The existing lp completion carries the actual energy norm of each column. -/
abbrev PekarElectronFockEnergySpace (J : Type*) := lp (fun _ : J => E) 2

/-- Explicit coefficient-space structures export the energy norm without
changing any global structure on the ORIGINAL orthogonal H1 subtype. -/
instance pekarElectronFockEnergySpace_module (J : Type*) : Module ℂ (PekarElectronFockEnergySpace J) :=
  inferInstance
instance pekarElectronFockEnergySpace_normedSpace (J : Type*) : NormedSpace ℂ (PekarElectronFockEnergySpace J) :=
  inferInstance
instance pekarElectronFockEnergySpace_inner (J : Type*) : Inner ℂ (PekarElectronFockEnergySpace J) :=
  inferInstance
instance pekarElectronFockEnergySpace_innerProductSpace (J : Type*) :
    InnerProductSpace ℂ (PekarElectronFockEnergySpace J) := inferInstance
instance pekarElectronFockEnergySpace_completeSpace (J : Type*) : CompleteSpace (PekarElectronFockEnergySpace J) :=
  inferInstance

lemma pekarElectronFockEnergySpace_complete (J : Type*) : CompleteSpace (PekarElectronFockEnergySpace J) :=
  inferInstance

lemma pekarElectronFockEnergySpace_norm_sq {J : Type*} (U : PekarElectronFockEnergySpace J) :
    ‖U‖^2=∑' j, pekarElectronForm pekarCenteredMinimizer (U j).val := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) U
  have he (j : J) : ‖U j‖^2=pekarElectronForm pekarCenteredMinimizer (U j).val :=
    pekarElectronEnergy_norm_sq pekarCenteredMinimizer pekarCenteredMinimizer_mass
      pekarCenteredMinimizer_energy pekarHessianRealProfile pekarHessianRealProfile_contDiff
      pekarHessianRealProfile_pos pekarHessianRealProfile_ae (U j)
  have h' : HasSum (fun j => pekarElectronForm pekarCenteredMinimizer (U j).val) (‖U‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,he] using h
  exact h'.tsum_eq.symm

/-- Actual inclusion into the ORIGINAL electron-Fock Hilbert space through
its existing residual-basis isometry, not a postulated tensor embedding. -/
def pekarElectronFockEnergyInclusion {J : Type*} (b : HilbertBasis J ℂ Spatial.Bosons.BosonicFockSpace) :
    PekarElectronFockEnergySpace J →L[ℂ] Spatial.Bosons.ElectronPhononSpace :=
  (residualElectronCoordinateIsometry b.orthonormal).toContinuousLinearMap.comp
    (hilbertSumMap (pekarElectronEnergyInclusion pekarCenteredMinimizer))

/-- Source elementary energy tensor in its actual coefficient space. -/
def pekarElectronFockEnergyTensor {J : Type*} (b : HilbertBasis J ℂ Spatial.Bosons.BosonicFockSpace)
    (h : E) (v : Spatial.Bosons.BosonicFockSpace) : PekarElectronFockEnergySpace J :=
  ⟨fun j => (b.repr v j) • h,by
    apply (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr
    have hs := (lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) (b.repr v)).summable.mul_right (‖h‖^2)
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,norm_smul,mul_pow] using hs⟩

lemma pekarElectronFockEnergyTensor_inner {J : Type*} (b : HilbertBasis J ℂ Spatial.Bosons.BosonicFockSpace)
    (h k : E) (v w : Spatial.Bosons.BosonicFockSpace) :
    ⟪pekarElectronFockEnergyTensor b h v,pekarElectronFockEnergyTensor b k w⟫_ℂ=
      ⟪h,k⟫_ℂ*⟪v,w⟫_ℂ := by
  have hs := (lp.hasSum_inner (𝕜 := ℂ) (b.repr v) (b.repr w)).mul_left (inner ℂ h k)
  rw [b.repr.inner_map_map] at hs
  have ht := lp.hasSum_inner (𝕜 := ℂ) (pekarElectronFockEnergyTensor b h v)
    (pekarElectronFockEnergyTensor b k w)
  apply ht.unique
  apply hs.congr_fun
  intro j
  change inner ℂ ((b.repr v j) • h) ((b.repr w j) • k)=_
  simp only [inner_smul_left,inner_smul_right,RCLike.inner_apply']
  ring

/-- Literal source a(h,h) times the ORIGINAL Fock mass. -/
lemma pekarElectronFockEnergyTensor_norm_sq {J : Type*} (b : HilbertBasis J ℂ Spatial.Bosons.BosonicFockSpace)
    (h : E) (v : Spatial.Bosons.BosonicFockSpace) :
    ‖pekarElectronFockEnergyTensor b h v‖^2=pekarElectronForm pekarCenteredMinimizer h.val*‖v‖^2 := by
  have hi := pekarElectronFockEnergyTensor_inner b h h v v
  change inner ℂ (pekarElectronFockEnergyTensor b h v) (pekarElectronFockEnergyTensor b h v)=
    pekarElectronSesq pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy h.val h.val*
      inner ℂ v v at hi
  rw [pekarElectronSesq_self] at hi
  simp only [inner_self_eq_norm_sq_to_K] at hi
  have hre := congrArg (RCLike.re : ℂ → ℝ) hi
  simpa [pow_two,RCLike.mul_re,RCLike.mul_im] using hre

end Spatial.Analysis
