import ExcitationUpperBound.Fiber.PhysicalNumberGraphEnergy
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

def freeFormRadialInputLinear : Spatial.Bosons.FreeFormDomain →ₗ[ℂ] freeMomentumModulus.domain where
  toFun u := ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def freeFormRadialLinear : Spatial.Bosons.FreeFormDomain →ₗ[ℂ] Spatial.Bosons.ElectronPhononSpace :=
  freeMomentumModulus.toFun.comp freeFormRadialInputLinear

theorem freeFormRadialLinear_bound (u : Spatial.Bosons.FreeFormDomain) : ‖freeFormRadialLinear u‖ ≤ ‖u‖ := by
  have h := freeForm_norm_identity u
  change ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + ‖freeFormRadialLinear u‖ ^ 2 +
    ‖freeRootNumber ⟨u.val, freeForm_rootNumber_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 at h
  nlinarith [sq_nonneg ‖u.val‖,
    sq_nonneg ‖freeRootNumber ⟨u.val, freeForm_rootNumber_mem (show freeFormOperator.domain from u)⟩‖,
    norm_nonneg u, norm_nonneg (freeFormRadialLinear u)]

def freeFormRadialMap : Spatial.Bosons.FreeFormDomain →L[ℂ] Spatial.Bosons.ElectronPhononSpace :=
  freeFormRadialLinear.mkContinuous 1 (fun u => by
    simpa only [one_mul] using freeFormRadialLinear_bound u)

def originalNumberGraphFamilyCLM : Spatial.Bosons.FreeFormDomain →L[ℂ]
    Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (numberGraphBochnerUnitary volume Spatial.Bosons.Sector (1 / 2) (by norm_num)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    freeFormNumberMap

@[simp] theorem originalNumberGraphFamilyCLM_apply (u : Spatial.Bosons.FreeFormDomain) :
    originalNumberGraphFamilyCLM u = originalNumberGraphFamily u := rfl

/-- Exact norm of the original full form graph in its original kinetic and
shifted-number components. -/
theorem freeForm_radial_number_norm_sq (u : Spatial.Bosons.FreeFormDomain) :
    ‖u‖ ^ 2 = ‖freeFormRadialMap u‖ ^ 2 + ‖originalNumberGraphFamilyCLM u‖ ^ 2 := by
  have hf := freeForm_norm_identity u
  change ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + ‖freeFormRadialMap u‖ ^ 2 +
    ‖freeRootNumber ⟨u.val, freeForm_rootNumber_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 at hf
  have hn := freeFormNumberMap_norm_sq u
  rw [uniformRootInput_action] at hn
  have hg : ‖originalNumberGraphFamilyCLM u‖ = ‖freeFormNumberMap u‖ := by
    change ‖(numberGraphBochnerUnitary volume Spatial.Bosons.Sector (1 / 2) (by norm_num)).symm
      (freeFormNumberMap u)‖ = ‖freeFormNumberMap u‖
    exact LinearIsometryEquiv.norm_map _ _
  rw [hg]
  linarith

theorem freeForm_radial_number_dist_bound (u v : Spatial.Bosons.FreeFormDomain) :
    ‖u - v‖ ≤ ‖freeFormRadialMap u - freeFormRadialMap v‖ +
      ‖originalNumberGraphFamilyCLM u - originalNumberGraphFamilyCLM v‖ := by
  have h := freeForm_radial_number_norm_sq (u - v)
  rw [map_sub, map_sub] at h
  have hp := mul_nonneg (norm_nonneg (freeFormRadialMap u - freeFormRadialMap v))
    (norm_nonneg (originalNumberGraphFamilyCLM u - originalNumberGraphFamilyCLM v))
  nlinarith [norm_nonneg (u - v), norm_nonneg (freeFormRadialMap u - freeFormRadialMap v),
    norm_nonneg (originalNumberGraphFamilyCLM u - originalNumberGraphFamilyCLM v)]

end Spatial.Analysis
