import ExcitationUpperBound.Fiber.PhysicalSingularInteractionWeyl
import ExcitationUpperBound.Fock.ConstantWeylPhysicalEnergyComponents
import ExcitationUpperBound.Pekar.PhysicalElectronFormCanonical
import ExcitationUpperBound.Pekar.WeylScalarIdentities
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform
local notation "S" => weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

/-- Exact Weyl energy identity for the ORIGINAL physical singular form and
an arbitrary actual form state. No energy bound or product-state premise. -/
theorem fullSpacePhysicalForm_weyl {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (α : ℝ) (ha : 1 ≤ α) (u : Spatial.Bosons.FreeFormDomain)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace)
    (hG : G.val (SobolevMultiIndex.zero 1) = u.val) (f : Spatial.Bosons.OneBoson) :
    (fullSpacePhysicalForm α ha (show freeFormOperator.domain from constantWeylFormInput f u)
      (show freeFormOperator.domain from constantWeylFormInput f u)).re =
    (fullSpacePhysicalForm α ha (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re +
    α⁻¹ ^ 2 * (2 * (inner ℂ u.val ((ordinaryAnnihilationHalfMap f).compLpL 2 volume
      (originalNumberGraphFamily u))).re + ‖f‖ ^ 2 * ‖u.val‖ ^ 2) -
    2 * (((α⁻¹ : ℝ) : ℂ) * inner ℂ (pekarPhysicalResidualDensityField b G) f).re := by
  rw [fullSpacePhysicalForm_diagonal_kinetic α ha (constantWeylFormInput f u),
    fullSpacePhysicalForm_diagonal_kinetic α ha u, constantWeylFormInput_number_energy,
    physicalSingularInteraction_weyl b α ha u G hG f]
  have hK := constantWeylFreeInput_momentum_norm f u
  change ‖freeMomentumModulus ⟨(constantWeylFormInput f u).val,
    freeForm_momentum_mem (show freeFormOperator.domain from constantWeylFormInput f u)⟩‖ =
    ‖freeMomentumModulus ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ at hK
  rw [hK, Complex.add_re]
  ring

/-- The actual shifted interaction is the original singular annihilation
pairing minus the constant-field annihilation term, with exact scaling. -/
def physicalShiftedInteraction (α : ℝ) (ha : 1 ≤ α) (φ : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) : ℝ :=
  -2 * (S α ha (dilationAmplitude (2 * Real.pi))
    (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u)).re +
  2 * α⁻¹ ^ 2 * (inner ℂ u.val
    ((ordinaryAnnihilationHalfMap ((α : ℂ) • φ)).compLpL 2 volume (originalNumberGraphFamily u))).re

/-- Exact source completion around the single original centered Pekar field,
homogeneous in the state, on the genuine physical weak electron graph. -/
theorem fullSpacePhysicalForm_pekar_completion {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (α : ℝ) (ha : 1 ≤ α) (u : Spatial.Bosons.FreeFormDomain)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace)
    (hG : G.val (SobolevMultiIndex.zero 1) = u.val)
    (hgrad : residualElectronGradientNorm G =
      ‖freeMomentumModulus ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖) :
    (fullSpacePhysicalForm α ha
      (show freeFormOperator.domain from constantWeylFormInput ((α : ℂ) • pekarChosenField) u)
      (show freeFormOperator.domain from constantWeylFormInput ((α : ℂ) • pekarChosenField) u)).re -
      pekarMassEnergy 1 * ‖u.val‖ ^ 2 =
    pekarPhysicalElectronForm b pekarCenteredMinimizer G +
      α⁻¹ ^ 2 * ‖Spatial.Bosons.physicalNumberPower (1 / 2) (uniformRootInput u)‖ ^ 2 +
      physicalShiftedInteraction α ha pekarChosenField u := by
  have hw := fullSpacePhysicalForm_weyl b α ha u G hG ((α : ℂ) • pekarChosenField)
  rw [fullSpacePhysicalForm_diagonal_kinetic α ha u] at hw
  rw [pekarPhysicalElectronForm_eq_gradient, hG, hgrad]
  have hp : 0 < α := by linarith
  have hscale : α⁻¹ ^ 2 * ‖(α : ℂ) • pekarChosenField‖ ^ 2 = -2 * pekarMassEnergy 1 := by
    rw [weylDisplacement_scaled_norm α hp.ne']
    exact pekar_minimizer_interaction_energy pekarCenteredMinimizer
      pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
  rw [weylDisplacement_scaled_pairing α hp.ne'] at hw
  unfold physicalShiftedInteraction
  exact pekarWeylCompletion_scalar _ _ _ _ _ _ _ _ _ _ hw hscale

end Spatial.Analysis
