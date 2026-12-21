import ExcitationUpperBound.Energy.Product.ProductEnergyCompletion

/-!
# The singular centered product-energy limit

The finite-cutoff field expression converges to the actual Hamiltonian
pairing after the Coulomb scalar cancellation. No pointwise singular
field vector is introduced.
-/

noncomputable section
set_option autoImplicit false

namespace Spatial

open MeasureTheory Filter Bosons Analysis Operators
open scoped Topology InnerProductSpace

variable {J : Type*}
local notation "cv" => dilationAmplitude (2 * Real.pi)

theorem physicalCutoffInteraction_pairing_tendsto
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 1 ≤ α)
    (u v : (jointMomentumNumber b).domain) :
    Tendsto (fun ℓ : PositiveCutoff => weightedFiberCutoffHermitianForm unitConfigurationWeight
      unitConfigurationWeight_measurable (r := 1) (by norm_num)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation b α hα (-cv) ℓ
      (fiberPhysicalGraphLift b α hα u) (fiberPhysicalGraphLift b α hα v)) atTop
      (𝓝 (fiberInteractionGraphForm b α hα
        (fiberPhysicalGraphLift b α hα u) (fiberPhysicalGraphLift b α hα v))) := by
  have ht := weightedFiberSingularHermitianForm_tendsto unitConfigurationWeight
    unitConfigurationWeight_measurable (r := 1) (by norm_num)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation b
    unitConfigurationWeight_covariance α hα (-cv)
  have hu := ((ContinuousLinearMap.apply' _ (starRingEnd ℂ)
    (fiberPhysicalGraphLift b α hα u)).continuous.tendsto _).comp ht
  have hv := ((ContinuousLinearMap.apply ℂ ℂ
    (fiberPhysicalGraphLift b α hα v)).continuous.tendsto _).comp hu
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply',
    ContinuousLinearMap.apply_apply, fiberInteractionGraphForm] using hv

theorem pekarCutoffPotential_pairing_tendsto
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (Γ V : Spatial.Bosons.BosonicFockSpace) :
    Tendsto (fun n : ℕ => ⟪fiberTrialProjectionL1 b P g
      (bochnerTensorL1 (pekarCutoffPotentialProductL1 ((n : ℝ) + 1)) Γ), V⟫_ℂ) atTop
      (𝓝 ((-2 : ℂ) * ⟪fiberTrialProjectionL1 b P g
        (bochnerTensorL1 (pekarRieszProductL1 pekarChosenField) Γ), V⟫_ℂ)) := by
  let A : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ] IntegrableElectronPhononSpace :=
    (ContinuousLinearMap.compLpL₂ 1 volume
      ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace).flip)) Γ
  have hA := (A.continuous.tendsto _).comp pekarCutoffPotentialProductL1_tendsto
  have hS := ((fiberTrialProjectionL1 b P g).continuous.tendsto _).comp hA
  have hi := hS.inner (𝕜 := ℂ) (tendsto_const_nhds (x := V))
  change Tendsto (fun n : ℕ => ⟪fiberTrialProjectionL1 b P g
      (bochnerTensorL1 (pekarCutoffPotentialProductL1 ((n : ℝ) + 1)) Γ), V⟫_ℂ) atTop
    (𝓝 ⟪fiberTrialProjectionL1 b P g
      (A ((-2 : ℂ) • pekarRieszProductL1 pekarChosenField)), V⟫_ℂ) at hi
  have hAeq (f : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3)) :
      A f = bochnerTensorL1 f Γ := rfl
  have hn : A ((-2 : ℂ) • pekarRieszProductL1 pekarChosenField) =
      (-2 : ℂ) • bochnerTensorL1 (pekarRieszProductL1 pekarChosenField) Γ := by
    rw [map_smul, hAeq]
  simpa only [hn, map_smul, inner_smul_left, map_neg, map_ofNat] using hi

/-- The singular field term after the genuine scalar-potential cancellation. -/
theorem pekarProduct_singularField_pairing_tendsto
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (Γ : PhononNumberFormGraph)
    (v : (jointMomentumNumber b).domain) :
    Tendsto (fun n : ℕ => ((α⁻¹ : ℝ) : ℂ) *
      ⟪fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
        (pekarElectronFieldL1
          (physicalInverseNormCutoffSmearing (-cv) (positiveNatCutoff n).val
            (positiveNatCutoff n).property) 0 Γ), v.val⟫_ℂ) atTop
      (𝓝 (fiberInteractionGraphForm b α hα
        (fiberPhysicalGraphLift b α hα (pekarProductFiberFormInput b α P Γ))
        (fiberPhysicalGraphLift b α hα v) +
        (2 : ℂ) * ⟪fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
          (bochnerTensorL1 (pekarRieszProductL1 pekarChosenField)
            (numberDomainEmbedding (1 / 2) (by norm_num) Γ)), v.val⟫_ℂ)) := by
  have ht := (physicalCutoffInteraction_pairing_tendsto b α hα
    (pekarProductFiberFormInput b α P Γ) v).comp positiveNatCutoff_tendsto
  have hp := pekarCutoffPotential_pairing_tendsto b P (pekarCoherentDisplacement α P)
    (numberDomainEmbedding (1 / 2) (by norm_num) Γ) v.val
  have hh := ht.sub hp
  simp only [Function.comp_def, pekarProduct_cutoffInteraction_pairing,
    positiveNatCutoff, add_sub_cancel_right] at hh
  convert! hh using 1
  congr 1
  ring

/-- Auxiliary finite-cutoff expression for the centered product pairing.
Its limit is the existing singular Hamiltonian, not a new definition of it. -/
def pekarProductCenteredCutoffPairing
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P : Spatial.EuclideanSpace3)
    (Γ : PhononNumberGraph) (V : Spatial.Bosons.BosonicFockSpace) (ℓ : PositiveCutoff) : ℂ :=
  ((α⁻¹ ^ 2 : ℝ) : ℂ) *
    ⟪fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
      (pekarElectronProductL1 [] (numberDomainNumber Γ)), V⟫_ℂ +
  ((α⁻¹ : ℝ) : ℂ) *
    ⟪fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
      (pekarElectronFieldL1 (physicalInverseNormCutoffSmearing (-cv) ℓ.val ℓ.property)
        (momentumDressedPekarField α P) (numberGraphFormInclusion Γ)), V⟫_ℂ

/-- Exact centered physical energy against every projected H¹ test section. -/
theorem pekarProductCenteredCutoffPairing_tendsto
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3)
    (Γ : PhononNumberGraph) (G : IntegrableElectronNumberGraph)
    (E : Fin 3 → IntegrableElectronPhononSpace)
    (hE : ∀ j : Fin 3, HasDerivAt (fun t : ℝ =>
      electronTranslationL1 (t • EuclideanSpace.single j (1 : ℝ))
        (electronNumberGraphInclusionL1 G)) (E j) 0) :
    let u := pekarProductFiberFormInput b α P (numberGraphFormInclusion Γ)
    let v := fiberTrialFormInput b P (pekarCoherentDisplacement α P) G E hE
    Tendsto (fun n => pekarProductCenteredCutoffPairing b α P Γ v.val (positiveNatCutoff n))
      atTop (𝓝 (fiberHamiltonianForm b α hα P u v -
        ((pekarMassEnergy 1 + ‖P‖ ^ 2 / (2 * α ^ 4 * landauPekarMass) : ℝ) : ℂ) *
          ⟪u.val, v.val⟫_ℂ)) := by
  dsimp only
  let v := fiberTrialFormInput b P (pekarCoherentDisplacement α P) G E hE
  let N : ℂ := ((α⁻¹ ^ 2 : ℝ) : ℂ) *
    ⟪fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
      (pekarElectronProductL1 [] (numberDomainNumber Γ)), v.val⟫_ℂ
  let F : ℂ := ((α⁻¹ : ℝ) : ℂ) *
    ⟪fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
      (pekarElectronProductL1 [] (ordinaryFieldHalfMap (momentumDressedPekarField α P)
        (numberGraphFormInclusion Γ))), v.val⟫_ℂ
  have h0 := pekarProduct_singularField_pairing_tendsto b α hα P
    (numberGraphFormInclusion Γ) v
  simp only [numberGraphFormInclusion_apply, numberGraphToFormGraph_embedding] at h0
  have ht := (tendsto_const_nhds (x := N)).add
    (h0.add (tendsto_const_nhds (x := F)))
  convert! ht using 1
  · funext n
    rw [pekarProductCenteredCutoffPairing, pekarElectronFieldL1_add_const]
    simp only [map_add, inner_add_left, mul_add, N, F, v, numberGraphFormInclusion_apply]
  · congr 1
    rw [pekarProductFiberFormInput_centered_pairing]
    change N + _ + _ + F = N + (_ + _ + F)
    simp only [v, numberGraphFormInclusion_apply]
    ring

end Spatial
