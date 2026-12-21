import ExcitationUpperBound.Trial.Projection.FiberProjectionNumberEnergy
import ExcitationUpperBound.Trial.Projection.FiberProjectionSingularInteraction
import ExcitationUpperBound.Fock.PhysicalFiberPairing

/-! Exact polarized physical energy in projected electron coordinates. -/

noncomputable section
set_option autoImplicit false

namespace Spatial

open Bosons Analysis
open scoped InnerProductSpace

variable {J : Type*}

theorem fiberTrialFormInput_kinetic_pairing
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F G : IntegrableElectronNumberGraph)
    (D E : Fin 3 → IntegrableElectronPhononSpace)
    (hD : ∀ j : Fin 3, HasDerivAt (fun t : ℝ =>
      electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ))
        (electronNumberGraphInclusionL1 F)) (D j) 0)
    (hE : ∀ j : Fin 3, HasDerivAt (fun t : ℝ =>
      electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ))
        (electronNumberGraphInclusionL1 G)) (E j) 0)
    (j : Fin 3) :
    ⟪phononMomentum b j
        (originalFiberMomentumInput b (fiberTrialFormInput b P g F D hD) j) -
          (P j : ℂ) • (fiberTrialFormInput b P g F D hD).val,
      phononMomentum b j
        (originalFiberMomentumInput b (fiberTrialFormInput b P g G E hE) j) -
          (P j : ℂ) • (fiberTrialFormInput b P g G E hE).val⟫_ℂ =
      ⟪fiberTrialProjectionL1 b P g (D j), fiberTrialProjectionL1 b P g (E j)⟫_ℂ := by
  rw [fiberTrialFormInput_momentum, fiberTrialFormInput_momentum,
    add_sub_cancel_left, add_sub_cancel_left, inner_smul_left, inner_smul_right,
    Complex.conj_I, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

theorem fiberTrialFormInput_pairing
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (F G : IntegrableElectronNumberGraph)
    (D E : Fin 3 → IntegrableElectronPhononSpace)
    (hD : ∀ j : Fin 3, HasDerivAt (fun t : ℝ =>
      electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ))
        (electronNumberGraphInclusionL1 F)) (D j) 0)
    (hE : ∀ j : Fin 3, HasDerivAt (fun t : ℝ =>
      electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ))
        (electronNumberGraphInclusionL1 G)) (E j) 0) :
    fiberHamiltonianForm b α hα P (fiberTrialFormInput b P g F D hD)
      (fiberTrialFormInput b P g G E hE) =
      (∑ j : Fin 3,
        ⟪fiberTrialProjectionL1 b P g (D j), fiberTrialProjectionL1 b P g (E j)⟫_ℂ) +
      ((α⁻¹ ^ 2 : ℝ) : ℂ) *
        ⟪numberHalfMap (fiberTrialNumberProjection b P g F),
          numberHalfMap (fiberTrialNumberProjection b P g G)⟫_ℂ +
      fiberInteractionGraphForm b α hα
        (fiberPhysicalGraphLift b α hα (fiberTrialFormInput b P g F D hD))
        (fiberPhysicalGraphLift b α hα (fiberTrialFormInput b P g G E hE)) := by
  rw [fiberHamiltonianForm_pairing_physical]
  simp only [fiberTrialFormInput_kinetic_pairing, fiberTrialFormInput_numberHalfMap]

end Spatial
