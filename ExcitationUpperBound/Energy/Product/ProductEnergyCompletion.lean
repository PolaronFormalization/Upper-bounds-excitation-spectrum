import ExcitationUpperBound.Energy.Product.ProductInteractionPairing
import ExcitationUpperBound.Energy.Product.ProductNumberPairing
import ExcitationUpperBound.Energy.Product.ProductElectronEquation
import ExcitationUpperBound.Trial.Projection.FiberProjectionEnergyPairing
import ExcitationUpperBound.Pekar.WeylScalarIdentities

/-!
# Exact centered energy with a Pekar product on the left

This file uses the original singular Hamiltonian form. The only limit
below is its already constructed ultraviolet form limit.
-/

noncomputable section
set_option autoImplicit false

namespace Spatial

open MeasureTheory Filter Bosons Analysis Operators
open scoped Topology InnerProductSpace

variable {J : Type*}
local notation "cv" => dilationAmplitude (2 * Real.pi)

theorem pekarProductFiberFormInput_kinetic_pairing
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P : Spatial.EuclideanSpace3)
    (Γ : PhononNumberFormGraph) (G : IntegrableElectronNumberGraph)
    (E : Fin 3 → IntegrableElectronPhononSpace)
    (hE : ∀ j : Fin 3, HasDerivAt (fun t : ℝ =>
      electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ))
        (electronNumberGraphInclusionL1 G)) (E j) 0) :
    (∑ j : Fin 3,
      ⟪phononMomentum b j (originalFiberMomentumInput b
          (pekarProductFiberFormInput b α P Γ) j) -
            (P j : ℂ) • (pekarProductFiberFormInput b α P Γ).val,
        phononMomentum b j (originalFiberMomentumInput b
          (fiberTrialFormInput b P (pekarCoherentDisplacement α P) G E hE) j) -
            (P j : ℂ) • (fiberTrialFormInput b P (pekarCoherentDisplacement α P) G E hE).val⟫_ℂ) =
    ⟪fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
        (pekarNegativeLaplacianProductL1 (numberDomainEmbedding (1 / 2) (by norm_num) Γ)),
      (fiberTrialFormInput b P (pekarCoherentDisplacement α P) G E hE).val⟫_ℂ := by
  trans ∑ j : Fin 3,
    ⟪fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
      (pekarElectronProductL1 [j] (numberDomainEmbedding (1 / 2) (by norm_num) Γ)),
      fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P) (E j)⟫_ℂ
  · apply Finset.sum_congr rfl
    intro j _
    exact fiberTrialFormInput_kinetic_pairing b P _
      (pekarElectronProductL1 [] Γ) G
      (fun k => pekarElectronProductL1 [k] (numberDomainEmbedding (1 / 2) (by norm_num) Γ))
      E (fun k => by
        rw [pekarElectronProductL1_number_inclusion]
        exact pekarElectronProductL1_translation_hasDerivAt [] _ k) hE j
  · exact pekarProduct_projection_kinetic_pairing b P _ _ _ E hE

theorem pekarProductFiberFormInput_number_pairing_expanded
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : α ≠ 0) (P : Spatial.EuclideanSpace3)
    (Γ : PhononNumberGraph) (v : (jointMomentumNumber b).domain) :
    ((α⁻¹ ^ 2 : ℝ) : ℂ) *
      ⟪Spatial.Bosons.phononNumberPower (1 / 2) (originalFiberNumberInput b
          (pekarProductFiberFormInput b α P (numberGraphFormInclusion Γ))),
        Spatial.Bosons.phononNumberPower (1 / 2) (originalFiberNumberInput b v)⟫_ℂ =
      ((α⁻¹ ^ 2 : ℝ) : ℂ) *
        ⟪fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
          (pekarElectronProductL1 [] (numberDomainNumber Γ)), v.val⟫_ℂ +
      ((α⁻¹ : ℝ) : ℂ) *
        ⟪fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
          (pekarElectronProductL1 [] (ordinaryFieldHalfMap (momentumDressedPekarField α P)
            (numberGraphFormInclusion Γ))), v.val⟫_ℂ +
      ((‖momentumDressedPekarField α P‖ ^ 2 : ℝ) : ℂ) *
        ⟪(pekarProductFiberFormInput b α P (numberGraphFormInclusion Γ)).val, v.val⟫_ℂ := by
  rw [pekarProductFiberFormInput_number_pairing]
  have hf (f : Spatial.Bosons.OneBoson) : numberDomainField f Γ =
      ordinaryFieldHalfMap f (numberGraphFormInclusion Γ) :=
    (numberFieldGraphValue_embedding f Γ).symm.trans (numberFieldGraphValue_halfMap f Γ)
  have he : conjugatedNumberOperator (pekarCoherentDisplacement α P) Γ =
      numberDomainNumber Γ +
        (α : ℂ) • ordinaryFieldHalfMap (momentumDressedPekarField α P)
          (numberGraphFormInclusion Γ) +
        ((‖pekarCoherentDisplacement α P‖ ^ 2 : ℝ) : ℂ) •
          numberDomainEmbedding 1 zero_le_one Γ := by
    simp only [conjugatedNumberOperator, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, hf, pekarCoherentDisplacement,
      ordinaryFieldHalfMap_real_smul_smearing]
  rw [he, map_add, map_add, map_smul, map_smul, map_add, map_add, map_smul, map_smul,
    inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
    Complex.conj_ofReal, Complex.conj_ofReal]
  rw [pekarProductFiberFormInput_val_L1, numberGraphFormInclusion_apply,
    numberGraphToFormGraph_embedding]
  have hs : ((α⁻¹ ^ 2 : ℝ) : ℂ) * (α : ℂ) = ((α⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hn : ((α⁻¹ ^ 2 : ℝ) : ℂ) *
      ((‖pekarCoherentDisplacement α P‖ ^ 2 : ℝ) : ℂ) =
      ((‖momentumDressedPekarField α P‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, pekarCoherentDisplacement,
      weylDisplacement_scaled_norm α hα]
  simp only [mul_add, ← mul_assoc, hs, hn]

/-- The scalar center is the Pekar minimum plus the physical parabola. -/
theorem pekarDressedScalarCenter (α : ℝ) (hα : α ≠ 0) (P : Spatial.EuclideanSpace3) :
    3 * pekarMassEnergy 1 + ‖momentumDressedPekarField α P‖ ^ 2 =
      pekarMassEnergy 1 + ‖P‖ ^ 2 / (2 * α ^ 4 * landauPekarMass) := by
  rw [momentumDressedPekarField_norm_sq α hα P]
  have hv := pekar_minimizer_interaction_energy pekarCenteredMinimizer
    pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy
  change ‖pekarChosenField‖ ^ 2 = -2 * pekarMassEnergy 1 at hv
  rw [hv]
  ring

set_option maxHeartbeats 800000 in
theorem pekarProductFiberFormInput_centered_pairing
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (Γ : PhononNumberGraph) (G : IntegrableElectronNumberGraph)
    (E : Fin 3 → IntegrableElectronPhononSpace)
    (hE : ∀ j : Fin 3, HasDerivAt (fun t : ℝ =>
      electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ))
        (electronNumberGraphInclusionL1 G)) (E j) 0) :
    let u := pekarProductFiberFormInput b α P (numberGraphFormInclusion Γ)
    let v := fiberTrialFormInput b P (pekarCoherentDisplacement α P) G E hE
    fiberHamiltonianForm b α hα P u v -
      ((pekarMassEnergy 1 + ‖P‖ ^ 2 / (2 * α ^ 4 * landauPekarMass) : ℝ) : ℂ) *
        ⟪u.val, v.val⟫_ℂ =
      ((α⁻¹ ^ 2 : ℝ) : ℂ) *
        ⟪fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
          (pekarElectronProductL1 [] (numberDomainNumber Γ)), v.val⟫_ℂ +
      fiberInteractionGraphForm b α hα
        (fiberPhysicalGraphLift b α hα u) (fiberPhysicalGraphLift b α hα v) +
      (2 : ℂ) * ⟪fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
        (bochnerTensorL1 (pekarRieszProductL1 pekarChosenField)
          (numberDomainEmbedding 1 zero_le_one Γ)), v.val⟫_ℂ +
      ((α⁻¹ : ℝ) : ℂ) *
        ⟪fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
          (pekarElectronProductL1 [] (ordinaryFieldHalfMap (momentumDressedPekarField α P)
            (numberGraphFormInclusion Γ))), v.val⟫_ℂ := by
  dsimp only
  rw [fiberHamiltonianForm_pairing_physical,
    pekarProductFiberFormInput_kinetic_pairing,
    pekarProductFiberFormInput_number_pairing_expanded b α (by linarith : α ≠ 0)]
  simp only [numberGraphFormInclusion_apply, numberGraphToFormGraph_embedding,
    pekarNegativeLaplacianProductL1_eq, map_add, map_smul,
    inner_add_left, inner_smul_left, Complex.conj_ofReal, map_ofNat]
  have hu := pekarProductFiberFormInput_val_L1 b α P (numberGraphFormInclusion Γ)
  rw [numberGraphFormInclusion_apply, numberGraphToFormGraph_embedding] at hu
  rw [← hu]
  have hc : (((3 * pekarMassEnergy 1 : ℝ) : ℂ)) +
      ((‖momentumDressedPekarField α P‖ ^ 2 : ℝ) : ℂ) =
      ((pekarMassEnergy 1 + ‖P‖ ^ 2 / (2 * α ^ 4 * landauPekarMass) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, pekarDressedScalarCenter α (by linarith : α ≠ 0)]
  rw [← hc]
  ring

end Spatial
