import ExcitationUpperBound.Fiber.PhysicalFullSpaceLocalization
import StrongCoupling.Spatial.Energy.WeightedFiberSingularFormBounds
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform

/-- Compatibility of the two EXISTING lifts of the SAME original state.
Use injectivity of the original ambient graph inclusion, not a new model. -/
theorem fullPhysicalGraphLift_eq_alphaMap (α : ℝ) (ha : 1 ≤ α) (u : Spatial.Bosons.FreeFormDomain) :
    fullPhysicalGraphLift α ha (show freeFormOperator.domain from u) =
      alphaFullFormGraphMap α (by linarith) u := by
  apply alphaFullPhysicalInclusion_injective α
  rw [fullPhysicalGraphLift_ambient]
  change u.val = graphInclusion (alphaFullFormOperator α) (alphaFullFormOperator_closed α)
    (alphaFullFormGraphMap α (by linarith) u)
  rw [alphaFullFormGraphMap_inclusion, freeFormDomainInclusion_apply]

def fullPhysicalKineticRemainder : ℝ :=
  weightedFullInteractionRemainder unitConfigurationWeight unitConfigurationWeight_measurable
    (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation
    (-dilationAmplitude (2 * Real.pi)) + 1

theorem fullPhysicalKineticRemainder_pos : 0 < fullPhysicalKineticRemainder := by
  have h := weightedFullInteractionRemainder_nonneg unitConfigurationWeight unitConfigurationWeight_measurable
    (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation
    (-dilationAmplitude (2 * Real.pi))
  unfold fullPhysicalKineticRemainder
  linarith

/-- Uniform coercivity of the ORIGINAL physical negative-cv form, with
unscaled Nhalf and constants chosen before alpha and the state. -/
theorem fullSpacePhysicalForm_kinetic_number_coercivity (α : ℝ) (ha : 1 ≤ α) (u : Spatial.Bosons.FreeFormDomain) :
    (1 / 2 : ℝ) * (‖freeMomentumModulus
        ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 +
      α⁻¹ ^ 2 * ‖freeRootNumber
        ⟨u.val, freeForm_rootNumber_mem (show freeFormOperator.domain from u)⟩‖ ^ 2) -
      fullPhysicalKineticRemainder * ‖u.val‖ ^ 2 ≤
    (fullSpacePhysicalForm α ha (show freeFormOperator.domain from u) (show freeFormOperator.domain from u)).re := by
  let A := alphaFullFormGraphMap α (by linarith) u
  let Q := weightedFullAlphaHamiltonianForm unitConfigurationWeight unitConfigurationWeight_measurable
    (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation α ha
    (-dilationAmplitude (2 * Real.pi))
  have hs := (weightedFullAlphaHamiltonianForm_shift_bounds unitConfigurationWeight unitConfigurationWeight_measurable
    (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation α ha
    (-dilationAmplitude (2 * Real.pi)) A).1
  have hn := alphaFullFormGraphInput_norm_sq α (by linarith) u
  change ‖A‖ ^ 2 = ‖u.val‖ ^ 2 +
    ‖freeMomentumModulus ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 +
    α⁻¹ ^ 2 * ‖freeRootNumber ⟨u.val, freeForm_rootNumber_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 at hn
  have hA : alphaFullPhysicalInclusion α A = u.val := by
    change graphInclusion (alphaFullFormOperator α) (alphaFullFormOperator_closed α) A = u.val
    exact (alphaFullFormGraphMap_inclusion α (by linarith) u).trans (freeFormDomainInclusion_apply u)
  have hQ : Q A A = fullSpacePhysicalForm α ha (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u) := by
    have he := fullPhysicalGraphLift_eq_alphaMap α ha u
    have h := congrArg₂ (fun v w : AlphaFullFormDomain α => Q v w) he.symm he.symm
    exact h.trans (fullSpacePhysicalForm_apply α ha (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).symm
  change (1 / 2 : ℝ) * ‖A‖ ^ 2 ≤ (Q A A).re +
    fullPhysicalKineticRemainder * ‖alphaFullPhysicalInclusion α A‖ ^ 2 at hs
  rw [hA, hQ] at hs
  nlinarith only [hs, hn, sq_nonneg ‖u.val‖]

end Spatial.Analysis
