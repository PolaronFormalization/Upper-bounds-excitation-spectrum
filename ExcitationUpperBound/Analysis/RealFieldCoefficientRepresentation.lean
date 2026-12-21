import ExcitationUpperBound.Fock.UnitConfigurationCreation
import ExcitationUpperBound.Analysis.SharpFourierCutoffReality

/-! Riesz representation of a Fock coefficient of a real field.
The field is real-linear in its smearing, and no complex-linearity of Φ
is asserted. Real and imaginary coefficient functionals are represented separately. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
local notation "RF" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)
set_option maxHeartbeats 1000000

theorem ordinaryFieldHalfMap_unitConfiguration (g : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    ordinaryFieldHalfMap g u =
      configurationWeightedAnnihilationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
        (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g u +
      configurationWeightedCreationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
        (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g u := by
  rw [unitConfigurationAnnihilationHalfMap_apply, unitConfigurationCreationHalfMap_apply]
  rfl

theorem ordinaryFieldHalfMap_parameter_add (f g : Spatial.Bosons.OneBoson) (u : PhononNumberFormGraph) :
    ordinaryFieldHalfMap (f+g) u = ordinaryFieldHalfMap f u + ordinaryFieldHalfMap g u := by
  simp only [ordinaryFieldHalfMap_unitConfiguration, configurationWeightedAnnihilationHalfMap_add,
    configurationWeightedCreationHalfMap_add, add_apply]
  abel

theorem ordinaryFieldHalfMap_parameter_real_smul (a : ℝ) (f : Spatial.Bosons.OneBoson)
    (u : PhononNumberFormGraph) :
    ordinaryFieldHalfMap (a • f) u = a • ordinaryFieldHalfMap f u := by
  change ordinaryFieldHalfMap ((a : ℂ) • f) u = (a : ℂ) • ordinaryFieldHalfMap f u
  simp only [ordinaryFieldHalfMap_unitConfiguration, configurationWeightedAnnihilationHalfMap_smul,
    configurationWeightedCreationHalfMap_smul, smul_apply, Complex.conj_ofReal, smul_add]

private def realFieldParameterLinear (u : PhononNumberFormGraph) : RF →ₗ[ℝ] Spatial.Bosons.BosonicFockSpace where
  toFun f := ordinaryFieldHalfMap (hessianRealFieldInclusion f) u
  map_add' f g := by rw [map_add, ordinaryFieldHalfMap_parameter_add]
  map_smul' a f := by rw [map_smul, ordinaryFieldHalfMap_parameter_real_smul]; rfl

/-- Actual field application depends continuously and real-linearly on a real smearing. -/
def realFieldParameterMap (u : PhononNumberFormGraph) : RF →L[ℝ] Spatial.Bosons.BosonicFockSpace :=
  (realFieldParameterLinear u).mkContinuous (2 * ‖u‖) (fun f => by
    have h := ordinaryFieldHalfLinear_norm (hessianRealFieldInclusion f) u
    rw [norm_hessianRealFieldInclusion] at h
    exact h.trans_eq (by ring))

@[simp] theorem realFieldParameterMap_apply (u : PhononNumberFormGraph) (f : RF) :
    realFieldParameterMap u f = ordinaryFieldHalfMap (hessianRealFieldInclusion f) u := rfl

def realFieldCoefficientFunctional (v : Spatial.Bosons.BosonicFockSpace) (u : PhononNumberFormGraph) :
    RF →L[ℝ] ℂ :=
  ((innerSL ℂ v).restrictScalars ℝ).comp (realFieldParameterMap u)

/-- The one-particle vector encoding one genuine Fock coefficient of Φ. -/
def realFieldCoefficientVector (v : Spatial.Bosons.BosonicFockSpace) (u : PhononNumberFormGraph) : Spatial.Bosons.OneBoson :=
  hessianRealFieldInclusion ((InnerProductSpace.toDual ℝ RF).symm
    (Complex.reCLM.comp (realFieldCoefficientFunctional v u))) +
  Complex.I • hessianRealFieldInclusion ((InnerProductSpace.toDual ℝ RF).symm
    (Complex.imCLM.comp (realFieldCoefficientFunctional v u)))

theorem realFieldCoefficientVector_pairing (v : Spatial.Bosons.BosonicFockSpace)
    (u : PhononNumberFormGraph) (f : RF) :
    ⟪hessianRealFieldInclusion f, realFieldCoefficientVector v u⟫_ℂ =
      ⟪v, ordinaryFieldHalfMap (hessianRealFieldInclusion f) u⟫_ℂ := by
  have hr : ⟪f, (InnerProductSpace.toDual ℝ RF).symm
      (Complex.reCLM.comp (realFieldCoefficientFunctional v u))⟫_ℝ =
      (⟪v, ordinaryFieldHalfMap (hessianRealFieldInclusion f) u⟫_ℂ).re := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rfl
  have hi : ⟪f, (InnerProductSpace.toDual ℝ RF).symm
      (Complex.imCLM.comp (realFieldCoefficientFunctional v u))⟫_ℝ =
      (⟪v, ordinaryFieldHalfMap (hessianRealFieldInclusion f) u⟫_ℂ).im := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rfl
  rw [realFieldCoefficientVector, inner_add_right, inner_smul_right,
    hessianRealFieldInclusion_inner, hessianRealFieldInclusion_inner, hr, hi]
  apply Complex.ext <;> simp

/-- The same equality for a concrete complex carrier vector proved real by conjugation. -/
theorem realFieldCoefficientVector_pairing_of_real (v : Spatial.Bosons.BosonicFockSpace)
    (u : PhononNumberFormGraph) (f : Spatial.Bosons.OneBoson) (hf : sobolevL2Conjugation f = f) :
    ⟪f, realFieldCoefficientVector v u⟫_ℂ = ⟪v, ordinaryFieldHalfMap f u⟫_ℂ := by
  have h := realFieldCoefficientVector_pairing v u (complexFieldRealPart f)
  rwa [realFieldInclusion_realPart_of_conjugation f hf] at h

end Spatial.Analysis
