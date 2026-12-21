import ExcitationUpperBound.Fock.ConstantWeylNumberEnergy
import ExcitationUpperBound.Fock.ConstantWeylNumberGraphFamily
import ExcitationUpperBound.Fiber.PhysicalFormKineticCoercivity
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Original canonical number slices embed as the actual full form state. -/
theorem originalNumberGraphFamily_embedding (u : Spatial.Bosons.FreeFormDomain) :
    (numberDomainEmbedding (1 / 2) (by norm_num)).compLpL 2 volume (originalNumberGraphFamily u) = u.val := by
  apply Lp.ext
  filter_upwards [(numberDomainEmbedding (1 / 2) (by norm_num)).coeFn_compLpL
    (originalNumberGraphFamily u), originalNumberGraphFamily_embedding_ae u] with x he hu
  exact he.trans hu

/-- Exact original unscaled number-half energy under constant photon Weyl. -/
theorem constantWeylFormInput_number_energy (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.FreeFormDomain) :
    ‖Spatial.Bosons.physicalNumberPower (1 / 2) (uniformRootInput (constantWeylFormInput f u))‖ ^ 2 =
      ‖Spatial.Bosons.physicalNumberPower (1 / 2) (uniformRootInput u)‖ ^ 2 +
      2 * (inner ℂ u.val ((ordinaryAnnihilationHalfMap f).compLpL 2 volume
        (originalNumberGraphFamily u))).re + ‖f‖ ^ 2 * ‖u.val‖ ^ 2 :=
  fiberWeyl_const_physicalNumber_energy f (originalNumberGraphFamily u)
    (uniformRootInput u) (uniformRootInput (constantWeylFormInput f u))
    (originalNumberGraphFamily_embedding u) rfl

/-- Original physical full-space form in its native kinetic/number variables,
with the actual positive-cv singular annihilation pairing and factor minus two. -/
theorem fullSpacePhysicalForm_diagonal_kinetic (α : ℝ) (ha : 1 ≤ α) (u : Spatial.Bosons.FreeFormDomain) :
    (fullSpacePhysicalForm α ha (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re =
    ‖freeMomentumModulus ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 +
      α⁻¹ ^ 2 * ‖Spatial.Bosons.physicalNumberPower (1 / 2) (uniformRootInput u)‖ ^ 2 -
      2 * (weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight
        unitConfigurationWeight_measurable (r := 1) (by norm_num) unitConfigurationWeight_bound
        unitConfigurationWeight_permutation α ha (dilationAmplitude (2 * Real.pi))
        (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u)).re := by
  have h := fullSpacePhysicalForm_diagonal_graph α ha u
  have hn := freeForm_norm_identity u
  rw [uniformRootInput_action] at h ⊢
  nlinarith only [h, hn]

end Spatial.Analysis
