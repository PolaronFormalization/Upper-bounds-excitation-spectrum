import ExcitationUpperBound.Trial.Electron.ElectronFieldL1
import ExcitationUpperBound.Trial.CutoffScalarCompletion
import ExcitationUpperBound.Trial.Projection.FiberProjectionSingularInteraction

/-!
# The original cutoff interaction with a Pekar product on the left

Both the vector-valued field term and its scalar potential are literal
Bochner L¹ sections. The auxiliary cutoff is the Hamiltonian cutoff.
-/

noncomputable section
set_option autoImplicit false

namespace Spatial

open MeasureTheory Filter Bosons Analysis Operators
open scoped Topology InnerProductSpace

variable {J : Type*}
local notation "cv" => dilationAmplitude (2 * Real.pi)

theorem pekarProductFiberFormInput_val_L1
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P : Spatial.EuclideanSpace3)
    (Γ : PhononNumberFormGraph) :
    (pekarProductFiberFormInput b α P Γ).val =
      fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
        (pekarElectronProductL1 [] (numberDomainEmbedding (1 / 2) (by norm_num) Γ)) := by
  change fiberTrialProjectionL1 b P _
    (electronNumberGraphInclusionL1 (pekarElectronProductL1 [] Γ)) = _
  rw [pekarElectronProductL1_number_inclusion]

theorem pekarProductFiberFormInput_numberGraph
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (Γ : PhononNumberFormGraph) :
    alphaFiberNumberMap b α hα
      (fiberPhysicalGraphLift b α hα (pekarProductFiberFormInput b α P Γ)) =
      fiberTrialNumberProjection b P (pekarCoherentDisplacement α P)
        (pekarElectronProductL1 [] Γ) := by
  apply fiberPhysicalGraphLift_trialNumberProjection b α hα P _
    (L1.integrable_coeFn (pekarElectronProductL1 [] Γ))
  rw [pekarProductFiberFormInput_val_L1, fiberTrialProjectionL1_apply]
  apply fiberTrialProjection_congr
  filter_upwards [pekarElectronProductL1_ae [] Γ,
    pekarElectronProductL1_ae [] (numberDomainEmbedding (1 / 2) (by norm_num) Γ)] with x hx hy
  rw [hx, hy, map_smul]

theorem pekarProduct_conjugatedField_projection
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P : Spatial.EuclideanSpace3)
    (Γ : PhononNumberFormGraph) (L : ℝ) (hL : 0 < L) :
    ordinaryFieldHalfMap (physicalInverseNormCutoffSmearing (-cv) L hL)
      (fiberTrialNumberProjection b P (pekarCoherentDisplacement α P)
        (pekarElectronProductL1 [] Γ)) =
      fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
        (pekarElectronFieldL1 (physicalInverseNormCutoffSmearing (-cv) L hL) 0 Γ) +
      (α : ℂ) • fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
        (bochnerTensorL1 (pekarCutoffPotentialProductL1 L)
          (numberDomainEmbedding (1 / 2) (by norm_num) Γ)) := by
  rw [fiberTrialNumberProjection_field b P _ _
    (L1.integrable_coeFn (pekarElectronProductL1 [] Γ)), ← map_smul, ← map_add,
    fiberTrialProjectionL1_apply]
  apply fiberTrialProjection_congr
  filter_upwards [pekarElectronProductL1_ae [] Γ,
    pekarElectronFieldL1_ae (physicalInverseNormCutoffSmearing (-cv) L hL) 0 Γ,
    bochnerTensorL1_ae (pekarCutoffPotentialProductL1 L)
      (numberDomainEmbedding (1 / 2) (by norm_num) Γ),
    Lp.coeFn_add
      (pekarElectronFieldL1 (physicalInverseNormCutoffSmearing (-cv) L hL) 0 Γ)
      ((α : ℂ) • bochnerTensorL1 (pekarCutoffPotentialProductL1 L)
        (numberDomainEmbedding (1 / 2) (by norm_num) Γ)),
    Lp.coeFn_smul (α : ℂ) (bochnerTensorL1 (pekarCutoffPotentialProductL1 L)
      (numberDomainEmbedding (1 / 2) (by norm_num) Γ)),
    pekarCutoffPotentialProductL1_scaled_ae α P L hL] with x hΓ hf ht ha hs hp
  simp only [conjugatedTrialFieldSection, hΓ, map_smul, ha, Pi.add_apply, hs,
    Pi.smul_apply, hf, ht, add_zero, coordinateWordDerivative, smul_smul, hp]
  rfl

theorem pekarProduct_cutoffInteraction_pairing
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (Γ : PhononNumberFormGraph)
    (v : (jointMomentumNumber b).domain) (ℓ : PositiveCutoff) :
    weightedFiberCutoffHermitianForm unitConfigurationWeight
      unitConfigurationWeight_measurable (r := 1) (by norm_num)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation b α hα (-cv) ℓ
      (fiberPhysicalGraphLift b α hα (pekarProductFiberFormInput b α P Γ))
      (fiberPhysicalGraphLift b α hα v) =
      ((α⁻¹ : ℝ) : ℂ) *
        ⟪fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
          (pekarElectronFieldL1 (physicalInverseNormCutoffSmearing (-cv) ℓ.val ℓ.property) 0 Γ),
          v.val⟫_ℂ +
        ⟪fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
          (bochnerTensorL1 (pekarCutoffPotentialProductL1 ℓ.val)
            (numberDomainEmbedding (1 / 2) (by norm_num) Γ)), v.val⟫_ℂ := by
  rw [weightedFiberCutoffHermitianForm_apply,
    unitConfigurationAnnihilationHalfMap_eq, unitConfigurationCreationHalfMap_apply]
  have he (f : Spatial.Bosons.OneBoson) (z : PhononNumberFormGraph) :
      ordinaryAnnihilationHalfMap f z + ordinaryCreationHalfMap f z =
        ordinaryFieldHalfMap f z := rfl
  rw [he]
  have hs := Spatial.Bosons.ordinaryField_symmetric
    (physicalInverseNormCutoffSmearing (-cv) ℓ.val ℓ.property)
    (ordinaryFieldHalfInput _ (alphaFiberNumberMap b α hα
      (fiberPhysicalGraphLift b α hα (pekarProductFiberFormInput b α P Γ))))
    (ordinaryFieldHalfInput _ (alphaFiberNumberMap b α hα
      (fiberPhysicalGraphLift b α hα v)))
  change ⟪ordinaryFieldHalfMap _ _, numberDomainEmbedding (1 / 2) (by norm_num) _⟫_ℂ =
    ⟪numberDomainEmbedding (1 / 2) (by norm_num) _, ordinaryFieldHalfMap _ _⟫_ℂ at hs
  rw [alphaFiberNumberMap_ambient, alphaFiberNumberMap_ambient] at hs
  rw [← hs, fiberPhysicalGraphLift_ambient,
    pekarProductFiberFormInput_numberGraph, pekarProduct_conjugatedField_projection,
    inner_add_left, inner_smul_left, Complex.conj_ofReal, mul_add]
  have hcancel : ((α⁻¹ : ℝ) : ℂ) * (α : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith : α ≠ 0), Complex.ofReal_one]
  rw [← mul_assoc, hcancel, one_mul]

end Spatial
