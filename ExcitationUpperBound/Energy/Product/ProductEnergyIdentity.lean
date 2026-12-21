import ExcitationUpperBound.Trial.PhysicalEnergyLimits
import ExcitationUpperBound.Energy.Product.ProductEnergyKernel
import ExcitationUpperBound.Trial.ContractedFieldDecay
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The contracted kernel is the actual centered product energy

Electron contraction is performed at every finite physical interaction
cutoff. An integrable uniform envelope removes that cutoff, and uniqueness
of the original form limit identifies the result with the Hamiltonian.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Spatial

open MeasureTheory Filter Bosons Analysis Operators
open scoped Topology InnerProductSpace

variable {J : Type*}
local notation "cv" => dilationAmplitude (2 * Real.pi)

private theorem inner_integral_left_energy
    {F : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace} (hF : Integrable F) (v : Spatial.Bosons.BosonicFockSpace) :
    ⟪∫ x, F x,v⟫_ℂ = ∫ x,⟪F x,v⟫_ℂ := by
  rw [← inner_conj_symm, ← integral_inner hF, ← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => inner_conj_symm _ _)

theorem pekarCutoffField_relative_contraction
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P y : Spatial.EuclideanSpace3)
    (L : ℝ) (hL : 0 < L) (Γ : PhononNumberFormGraph) (Δ : Spatial.Bosons.BosonicFockSpace) :
    (∫ x, ⟪pekarElectronFieldL1 (physicalInverseNormCutoffSmearing (-cv) L hL)
        (momentumDressedPekarField α P) Γ x,
      relativeFiberTranslation b P (pekarCoherentDisplacement α P) y
        (pekarCenteredRepresentative (x+y) • Δ)⟫_ℂ) =
      pekarPhysicalWeylPairing b α P y
        (ordinaryFieldHalfMap (pekarCutoffContractedField L α P y) Γ) Δ := by
  let A := relativeFiberTranslation b P (pekarCoherentDisplacement α P) y
  let h := physicalInverseNormCutoffSmearing (-cv) L hL
  let f := momentumDressedPekarField α P
  have hW : Integrable (fun x => pekarElectronCrossWeight y x •
      ordinaryFieldHalfMap (oneBosonTranslation x h+f) Γ) := by
    have hi := (ordinaryFieldSmearingMap Γ).integrable_comp
      (pekarElectronWeightedSmearing_integrable h f y)
    simpa only [Function.comp_def,map_smul,ordinaryFieldSmearingMap_apply] using hi
  calc
    _ = ∫ x, ⟪pekarElectronCrossWeight y x •
        ordinaryFieldHalfMap (oneBosonTranslation x h+f) Γ,A Δ⟫_ℂ := by
      apply integral_congr_ae
      filter_upwards [pekarElectronFieldL1_ae h f Γ] with x hx
      rw [hx, map_smul, inner_smul_left, inner_smul_right]
      change starRingEnd ℂ (pekarCenteredRepresentative x) *
        (pekarCenteredRepresentative (x+y) * ⟪ordinaryFieldHalfMap (oneBosonTranslation x h+f) Γ,A Δ⟫_ℂ) =
          ⟪((pekarElectronCrossWeight y x : ℝ) : ℂ) •
            ordinaryFieldHalfMap (oneBosonTranslation x h+f) Γ,A Δ⟫_ℂ
      rw [inner_smul_left,Complex.conj_ofReal,pekarElectronCrossWeight_complex]
      simp only [RCLike.inner_apply']
      ring
    _ = ⟪∫ x,pekarElectronCrossWeight y x •
        ordinaryFieldHalfMap (oneBosonTranslation x h+f) Γ,A Δ⟫_ℂ :=
      (inner_integral_left_energy hW (A Δ)).symm
    _ = _ := by
      rw [pekarElectronWeightedField_integral]
      change ⟪ordinaryFieldHalfMap (pekarCutoffContractedField L α P y) Γ,
        relativeFiberTranslation b P (pekarCoherentDisplacement α P) y Δ⟫_ℂ = _
      rw [relativeFiberTranslation_pekar]
      rfl

theorem pekarElectronFieldProjection_inner_leading
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P : Spatial.EuclideanSpace3)
    (L : ℝ) (hL : 0 < L) (Γ : PhononNumberFormGraph) (Δ : Spatial.Bosons.BosonicFockSpace) :
    ⟪fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P)
      (pekarElectronFieldL1 (physicalInverseNormCutoffSmearing (-cv) L hL)
        (momentumDressedPekarField α P) Γ),pekarLeadingFiberProjection b α P Δ⟫_ℂ =
      ∫ y,pekarPhysicalWeylPairing b α P y
        (ordinaryFieldHalfMap (pekarCutoffContractedField L α P y) Γ) Δ := by
  rw [fiberTrialProjectionL1_apply,pekarLeadingFiberProjection,
    fiberTrialProjection_inner b P _
      (L1.integrable_coeFn (pekarElectronFieldL1 _ _ Γ))
      (pekarElectronProduct_integrable Δ)]
  simp_rw [pekarCutoffField_relative_contraction]

theorem relativeFiberTranslation_orbit_continuous
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (P : Spatial.EuclideanSpace3) (g : Spatial.Bosons.OneBoson)
    (v : Spatial.Bosons.BosonicFockSpace) :
    Continuous (fun y : Spatial.EuclideanSpace3 => relativeFiberTranslation b P g y v) := by
  have hp : Continuous (fun y : Spatial.EuclideanSpace3 => (y,Spatial.Bosons.weylUnitary g v)) :=
    continuous_id.prodMk continuous_const
  have ht := (fiberTranslation_continuous b P).comp hp
  dsimp only [Function.comp_def] at ht
  have hw := (Spatial.Bosons.weylUnitary g).symm.continuous.comp ht
  dsimp only [Function.comp_def] at hw
  simpa only [relativeFiberTranslation_apply] using hw

theorem pekarPhysicalFieldPairing_continuous
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P : Spatial.EuclideanSpace3)
    (f : Spatial.EuclideanSpace3 → OnePhonon) (hf : Continuous f)
    (Γ : PhononNumberFormGraph) (Δ : Spatial.Bosons.BosonicFockSpace) :
    Continuous (fun y => pekarPhysicalWeylPairing b α P y (ordinaryFieldHalfMap (f y) Γ) Δ) := by
  have hc := ((ordinaryFieldSmearingMap Γ).continuous.comp hf).inner
    (𝕜 := ℂ) (relativeFiberTranslation_orbit_continuous b P (pekarCoherentDisplacement α P) Δ)
  simpa only [Function.comp_def,ordinaryFieldSmearingMap_apply,relativeFiberTranslation_pekar,
    pekarPhysicalWeylPairing] using hc

theorem pekarCutoffContractedField_continuous (L α : ℝ) (P : Spatial.EuclideanSpace3) :
    Continuous (pekarCutoffContractedField L α P) :=
  ((Complex.continuous_re.comp pekarElectronAutocorrelation_continuous).smul continuous_const).sub
    ((sharpFourierCutoff L).continuous.comp pekarElectronCrossField_continuous)

theorem pekarDressedContractedField_continuous (α : ℝ) (P : Spatial.EuclideanSpace3) :
    Continuous (pekarDressedContractedField α P) := by
  change Continuous (fun y => pekarDressedContractedField α P y)
  simp_rw [pekarDressedContractedField_eq]
  exact ((Complex.continuous_re.comp pekarElectronAutocorrelation_continuous).smul
    continuous_const).sub pekarElectronCrossField_continuous

theorem pekarCutoffContractedField_norm (L α : ℝ) (P y : Spatial.EuclideanSpace3) :
    ‖pekarCutoffContractedField L α P y‖ ≤
      ‖pekarElectronAutocorrelation y‖ * ‖momentumDressedPekarField α P‖ +
        ‖pekarElectronCrossField y‖ := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _))
    (((sharpFourierCutoff L).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (sharpFourierCutoff_norm_le L)))

theorem pekarDressedContractedField_norm (α : ℝ) (P y : Spatial.EuclideanSpace3) :
    ‖pekarDressedContractedField α P y‖ ≤
      ‖pekarElectronAutocorrelation y‖ * ‖momentumDressedPekarField α P‖ +
        ‖pekarElectronCrossField y‖ := by
  rw [pekarDressedContractedField_eq]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _)) le_rfl

theorem pekarPhysicalFieldPairing_norm_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P y : Spatial.EuclideanSpace3)
    (f : Spatial.Bosons.OneBoson) (Γ : PhononNumberFormGraph) (Δ : Spatial.Bosons.BosonicFockSpace) :
    ‖pekarPhysicalWeylPairing b α P y (ordinaryFieldHalfMap f Γ) Δ‖ ≤
      2*‖f‖*‖Γ‖*‖Δ‖ := by
  have he : pekarPhysicalWeylPairing b α P y (ordinaryFieldHalfMap f Γ) Δ =
      ⟪ordinaryFieldHalfMap f Γ,
        relativeFiberTranslation b P (pekarCoherentDisplacement α P) y Δ⟫_ℂ := by
    rw [relativeFiberTranslation_pekar]
    rfl
  rw [he]
  apply (norm_inner_le_norm _ _).trans
  rw [relativeFiberTranslation_norm]
  exact mul_le_mul_of_nonneg_right (ordinaryFieldHalfLinear_norm f Γ) (norm_nonneg Δ)

def pekarContractedFieldPairingEnvelope (α : ℝ) (P : Spatial.EuclideanSpace3)
    (Γ : PhononNumberFormGraph) (Δ : Spatial.Bosons.BosonicFockSpace) (y : Spatial.EuclideanSpace3) : ℝ :=
  2*(‖pekarElectronAutocorrelation y‖*‖momentumDressedPekarField α P‖+
    ‖pekarElectronCrossField y‖)*‖Γ‖*‖Δ‖

theorem pekarContractedFieldPairingEnvelope_integrable (α : ℝ) (P : Spatial.EuclideanSpace3)
    (Γ : PhononNumberFormGraph) (Δ : Spatial.Bosons.BosonicFockSpace) :
    Integrable (pekarContractedFieldPairingEnvelope α P Γ Δ) := by
  exact (((pekarElectronAutocorrelation_integrable.norm.mul_const
    ‖momentumDressedPekarField α P‖).add pekarElectronCrossField_integrable.norm).const_mul 2 |>.mul_const
      ‖Γ‖).mul_const ‖Δ‖

theorem pekarDressedFieldPairing_integrable
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P : Spatial.EuclideanSpace3)
    (Γ : PhononNumberFormGraph) (Δ : Spatial.Bosons.BosonicFockSpace) :
    Integrable (fun y => pekarPhysicalWeylPairing b α P y
      (ordinaryFieldHalfMap (pekarDressedContractedField α P y) Γ) Δ) := by
  apply (pekarContractedFieldPairingEnvelope_integrable α P Γ Δ).mono'
    (pekarPhysicalFieldPairing_continuous b α P _
      (pekarDressedContractedField_continuous α P) Γ Δ).aestronglyMeasurable
  exact Eventually.of_forall fun y => (pekarPhysicalFieldPairing_norm_bound b α P y _ Γ Δ).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pekarDressedContractedField_norm α P y) (by norm_num))
        (norm_nonneg Γ)) (norm_nonneg Δ))

theorem pekarCutoffFieldPairing_integral_tendsto
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P : Spatial.EuclideanSpace3)
    (Γ : PhononNumberFormGraph) (Δ : Spatial.Bosons.BosonicFockSpace) :
    Tendsto (fun n : ℕ => ∫ y,pekarPhysicalWeylPairing b α P y
        (ordinaryFieldHalfMap (pekarCutoffContractedField ((n:ℝ)+1) α P y) Γ) Δ) atTop
      (𝓝 (∫ y,pekarPhysicalWeylPairing b α P y
        (ordinaryFieldHalfMap (pekarDressedContractedField α P y) Γ) Δ)) := by
  apply tendsto_integral_of_dominated_convergence (pekarContractedFieldPairingEnvelope α P Γ Δ)
  · intro n
    exact (pekarPhysicalFieldPairing_continuous b α P _
      (pekarCutoffContractedField_continuous ((n:ℝ)+1) α P) Γ Δ).aestronglyMeasurable
  · exact pekarContractedFieldPairingEnvelope_integrable α P Γ Δ
  · intro n
    exact Eventually.of_forall fun y =>
      (pekarPhysicalFieldPairing_norm_bound b α P y _ Γ Δ).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pekarCutoffContractedField_norm ((n:ℝ)+1) α P y)
              (by norm_num)) (norm_nonneg Γ)) (norm_nonneg Δ))
  · apply Eventually.of_forall
    intro y
    have hi := (pekarContractedFieldOperator_tendsto α P y Γ).inner (𝕜 := ℂ)
      (tendsto_const_nhds (x := relativeFiberTranslation b P (pekarCoherentDisplacement α P) y Δ))
    simpa only [relativeFiberTranslation_pekar,pekarPhysicalWeylPairing] using hi

theorem pekarElectronProductProjection_eq_leading
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P : Spatial.EuclideanSpace3) (Γ : Spatial.Bosons.BosonicFockSpace) :
    fiberTrialProjectionL1 b P (pekarCoherentDisplacement α P) (pekarElectronProductL1 [] Γ) =
      pekarLeadingFiberProjection b α P Γ := by
  rw [fiberTrialProjectionL1_apply,pekarLeadingFiberProjection]
  apply fiberTrialProjection_congr
  exact pekarElectronProductL1_ae [] Γ

theorem pekarProductEnergyKernel_integrable
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (P : Spatial.EuclideanSpace3) (Γ : PhononNumberGraph) :
    Integrable (pekarProductEnergyKernel b α P Γ) := by
  change Integrable (fun y => pekarProductEnergyKernel b α P Γ y)
  have hn := (pekarLeadingGramKernel_integrable b α P (numberDomainNumber Γ)
    (numberDomainEmbedding 1 zero_le_one Γ)).const_mul (((α⁻¹^2 : ℝ):ℂ))
  have hf := (pekarDressedFieldPairing_integrable b α P (numberGraphFormInclusion Γ)
    (numberDomainEmbedding 1 zero_le_one Γ)).const_mul (((α⁻¹ : ℝ):ℂ))
  convert! hn.add hf using 1
  funext y
  simp only [pekarProductEnergyKernel,pekarLeadingGramKernel,Pi.add_apply]
  ring

/-- The kernel estimated in the product-energy analysis is exactly the
centered energy of the actual physical fiber vector. -/
theorem pekarProductEnergyKernel_integral_eq
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (Γ : PhononNumberGraph) :
    let u := pekarProductFiberFormInput b α P (numberGraphFormInclusion Γ)
    fiberHamiltonianForm b α hα P u u -
      ((pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass) : ℝ):ℂ)*⟪u.val,u.val⟫_ℂ =
      ∫ y,pekarProductEnergyKernel b α P Γ y := by
  dsimp only
  have hv : (pekarProductFiberFormInput b α P (numberGraphFormInclusion Γ)).val =
      pekarLeadingFiberProjection b α P (numberDomainEmbedding 1 zero_le_one Γ) := by
    rw [pekarProductFiberFormInput_val_L1,pekarElectronProductProjection_eq_leading,
      numberGraphFormInclusion_apply,numberGraphToFormGraph_embedding]
  have ht := pekarProductCenteredCutoffPairing_product_tendsto b α hα P Γ Γ
  dsimp only at ht
  simp only [pekarProductCenteredCutoffPairing,hv,pekarElectronProductProjection_eq_leading,
    pekarLeadingFiberProjection_inner,pekarElectronFieldProjection_inner_leading,
    positiveNatCutoff] at ht
  have hi := (tendsto_const_nhds (x := (((α⁻¹^2 : ℝ):ℂ))*
      ∫ y,pekarLeadingGramKernel b α P (numberDomainNumber Γ)
        (numberDomainEmbedding 1 zero_le_one Γ) y)).add
    ((tendsto_const_nhds (x := (((α⁻¹ : ℝ):ℂ)))).mul
      (pekarCutoffFieldPairing_integral_tendsto b α P (numberGraphFormInclusion Γ)
        (numberDomainEmbedding 1 zero_le_one Γ)))
  have he := tendsto_nhds_unique ht hi
  rw [hv,pekarLeadingFiberProjection_inner]
  calc
    _ = _ := he
    _ = ∫ y,pekarProductEnergyKernel b α P Γ y := by
      have hn := (pekarLeadingGramKernel_integrable b α P (numberDomainNumber Γ)
        (numberDomainEmbedding 1 zero_le_one Γ)).const_mul (((α⁻¹^2 : ℝ):ℂ))
      have hf := (pekarDressedFieldPairing_integrable b α P (numberGraphFormInclusion Γ)
        (numberDomainEmbedding 1 zero_le_one Γ)).const_mul (((α⁻¹ : ℝ):ℂ))
      have hadd := integral_add hn hf
      rw [integral_const_mul,integral_const_mul] at hadd
      refine hadd.symm.trans ?_
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        simp only [pekarProductEnergyKernel,pekarLeadingGramKernel]
        ring

end Spatial
