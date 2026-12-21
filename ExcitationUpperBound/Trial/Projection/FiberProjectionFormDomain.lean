import ExcitationUpperBound.Trial.Projection.FiberProjectionContinuity
import ExcitationUpperBound.Trial.Projection.FiberProjectionNumberDomain
import ExcitationUpperBound.Fiber.Identity

/-!
# The trial integral in the original Hamiltonian form domain

The input carries actual Bochner L¹ number-graph regularity and actual L¹
electron derivatives. The output lies in the original common domain
`D(P_f) ∩ D(N^(1/2))`, with the ambient Fock norm. Momentum membership is
derived from the strong translation generator theorem.
-/

noncomputable section

namespace Spatial

open MeasureTheory Bosons Analysis
open scoped InnerProductSpace

variable {J : Type*}

/-- Integrable electron functions with values in the original number-form graph. -/
abbrev IntegrableElectronNumberGraph :=
  Lp PhononNumberFormGraph 1 (volume : Measure Spatial.EuclideanSpace3)

/-- The actual number-graph inclusion applied to the existing Bochner L¹ space. -/
def electronNumberGraphInclusionL1 :
    IntegrableElectronNumberGraph →L[ℂ] IntegrableElectronPhononSpace :=
  (numberDomainEmbedding (1 / 2) (by norm_num)).compLpL 1 volume

theorem electronNumberGraphInclusionL1_ae (F : IntegrableElectronNumberGraph) :
    electronNumberGraphInclusionL1 F =ᵐ[volume]
      fun x => numberDomainEmbedding (1 / 2) (by norm_num) (F x) :=
  (numberDomainEmbedding (1 / 2) (by norm_num)).coeFn_compLpL F

/-- The physical projection belongs to the unchanged Hamiltonian domain. -/
theorem fiberTrialProjection_form_mem
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F : IntegrableElectronNumberGraph) (D : Fin 3 → IntegrableElectronPhononSpace)
    (hD : ∀ j : Fin 3, HasDerivAt
      (fun t : ℝ => electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ))
        (electronNumberGraphInclusionL1 F)) (D j) 0) :
    fiberTrialProjectionL1 b P g (electronNumberGraphInclusionL1 F) ∈
      (jointMomentumNumber b).domain := by
  apply (jointMomentumNumber_domain b _).mpr
  constructor
  · apply (Submodule.mem_iInf _).mpr
    intro j
    exact (fiberTrialProjectionL1_momentum b P g
      (electronNumberGraphInclusionL1 F) (D j) j (hD j)).choose
  · rw [fiberTrialProjectionL1_apply,
      fiberTrialProjection_congr b P g (electronNumberGraphInclusionL1_ae F)]
    exact fiberTrialProjection_number_mem b P g (L1.integrable_coeFn F)

/-- The actual Bochner trial vector, now packaged in the original form domain. -/
def fiberTrialFormInput
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F : IntegrableElectronNumberGraph) (D : Fin 3 → IntegrableElectronPhononSpace)
    (hD : ∀ j : Fin 3, HasDerivAt
      (fun t : ℝ => electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ))
        (electronNumberGraphInclusionL1 F)) (D j) 0) :
    (jointMomentumNumber b).domain :=
  ⟨fiberTrialProjectionL1 b P g (electronNumberGraphInclusionL1 F),
    fiberTrialProjection_form_mem b P g F D hD⟩

@[simp] theorem fiberTrialFormInput_val
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F : IntegrableElectronNumberGraph) (D : Fin 3 → IntegrableElectronPhononSpace)
    (hD : ∀ j : Fin 3, HasDerivAt
      (fun t : ℝ => electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ))
        (electronNumberGraphInclusionL1 F)) (D j) 0) :
    (fiberTrialFormInput b P g F D hD).val =
      fiberTrialProjectionL1 b P g (electronNumberGraphInclusionL1 F) := rfl

theorem fiberTrialFormInput_momentum
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F : IntegrableElectronNumberGraph) (D : Fin 3 → IntegrableElectronPhononSpace)
    (hD : ∀ j : Fin 3, HasDerivAt
      (fun t : ℝ => electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ))
        (electronNumberGraphInclusionL1 F)) (D j) 0) (j : Fin 3) :
    phononMomentum b j (originalFiberMomentumInput b (fiberTrialFormInput b P g F D hD) j) =
      (P j : ℂ) • (fiberTrialFormInput b P g F D hD).val +
        Complex.I • fiberTrialProjectionL1 b P g (D j) := by
  obtain ⟨hm, he⟩ := fiberTrialProjectionL1_momentum b P g
    (electronNumberGraphInclusionL1 F) (D j) j (hD j)
  exact he

/-- The original kinetic energy becomes the projected electron derivative
energy, with the external momentum canceled exactly. -/
theorem fiberTrialFormInput_shifted_momentum_norm_sq
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F : IntegrableElectronNumberGraph) (D : Fin 3 → IntegrableElectronPhononSpace)
    (hD : ∀ j : Fin 3, HasDerivAt
      (fun t : ℝ => electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ))
        (electronNumberGraphInclusionL1 F)) (D j) 0) (j : Fin 3) :
    ‖phononMomentum b j (originalFiberMomentumInput b (fiberTrialFormInput b P g F D hD) j) -
      (P j : ℂ) • (fiberTrialFormInput b P g F D hD).val‖ ^ 2 =
        ‖fiberTrialProjectionL1 b P g (D j)‖ ^ 2 := by
  rw [fiberTrialFormInput_momentum, add_sub_cancel_left, norm_smul,
    Complex.norm_I, one_mul]

/-- Exact free and singular-interaction decomposition for this physical
trial vector; the interaction is still the original singular form. -/
theorem fiberTrialFormInput_energy
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F : IntegrableElectronNumberGraph) (D : Fin 3 → IntegrableElectronPhononSpace)
    (hD : ∀ j : Fin 3, HasDerivAt
      (fun t : ℝ => electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ))
        (electronNumberGraphInclusionL1 F)) (D j) 0) :
    SpatialVariational.energy (fiberHamiltonianForm b α hα P) (fiberTrialFormInput b P g F D hD) =
      (∑ j : Fin 3, ‖fiberTrialProjectionL1 b P g (D j)‖ ^ 2) +
      α⁻¹ ^ 2 * ‖Spatial.Bosons.phononNumberPower (1 / 2)
        (originalFiberNumberInput b (fiberTrialFormInput b P g F D hD))‖ ^ 2 +
      (fiberInteractionGraphForm b α hα
        (fiberPhysicalGraphLift b α hα (fiberTrialFormInput b P g F D hD))
        (fiberPhysicalGraphLift b α hα (fiberTrialFormInput b P g F D hD))).re := by
  rw [fiberHamiltonianForm_diagonal_physical]
  simp_rw [fiberTrialFormInput_shifted_momentum_norm_sq]

end Spatial
