import ExcitationUpperBound.Pekar.Electron.ElectronFockEnergySpace
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

lemma pekarElectronFockEnergyTensor_norm {J : Type*} (b : HilbertBasis J ℂ Spatial.Bosons.BosonicFockSpace)
    (h : pekarElectronOrthogonal pekarCenteredMinimizer) (v : Spatial.Bosons.BosonicFockSpace) :
    ‖pekarElectronFockEnergyTensor b h v‖=Real.sqrt (pekarElectronForm pekarCenteredMinimizer h.val)*‖v‖ := by
  have hq := pekarElectronForm_nonneg pekarCenteredMinimizer pekarCenteredMinimizer_mass
    pekarCenteredMinimizer_energy h.val
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [pekarElectronFockEnergyTensor_norm_sq,mul_pow,Real.sq_sqrt hq]

/-- Tensoring a Fock vector with a fixed ACTUAL energy column, as a bounded
complex-linear map into the specified complete coefficient energy space. -/
def pekarElectronFockEnergyTensorMap {J : Type*} (b : HilbertBasis J ℂ Spatial.Bosons.BosonicFockSpace)
    (h : pekarElectronOrthogonal pekarCenteredMinimizer) :
    Spatial.Bosons.BosonicFockSpace →L[ℂ] PekarElectronFockEnergySpace J :=
  ({ toFun := pekarElectronFockEnergyTensor b h
     map_add' := fun v w => by
       apply Subtype.ext
       funext j
       change (b.repr (v+w) j) • h=(b.repr v j) • h+(b.repr w j) • h
       rw [map_add]
       change (b.repr v j+b.repr w j) • h=_
       exact add_smul _ _ _
     map_smul' := fun c v => by
       apply Subtype.ext
       funext j
       change (b.repr (c • v) j) • h=c • ((b.repr v j) • h)
       rw [map_smul]
       change (c*b.repr v j) • h=_
       exact mul_smul _ _ _ } : Spatial.Bosons.BosonicFockSpace →ₗ[ℂ] PekarElectronFockEnergySpace J).mkContinuous
    (Real.sqrt (pekarElectronForm pekarCenteredMinimizer h.val))
    (fun v => (pekarElectronFockEnergyTensor_norm b h v).le)

end Spatial.Analysis
