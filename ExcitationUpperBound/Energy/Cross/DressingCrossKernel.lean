import ExcitationUpperBound.Energy.Cross.DressingCrossScalar
import ExcitationUpperBound.Energy.Cross.CrossFieldExterior
import ExcitationUpperBound.Fock.Number.NumberDampedFieldBounds

/-! The literal constant-dressing mixed kernel, its reduced-square-root
factorization, and its actual fixed number-damping estimate. -/

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
namespace Spatial
open MeasureTheory Analysis Bosons
open scoped InnerProductSpace ComplexConjugate
variable {I J : Type*}
local notation "ψ" => pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)

def pekarDressingCrossKernel (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (α : ℝ) (P : Spatial.EuclideanSpace3)
    (R : ℝ) (hR : 0<R) (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph)
    (y : Spatial.EuclideanSpace3) : ℂ :=
  ⟪tensorEmbedding volume ψ
      (ordinaryFieldHalfMap (momentumDressedPekarField α P) (numberGraphToFormGraph Γ)),
    (relativeFiberTranslation b P (pekarCoherentDisplacement α P) y).compLpL 2 volume
      (electronTranslationL2 y
        ((pekarCorrectionPhysicalSobolev bF R hR L hL Γ).val
          (SobolevMultiIndex.zero 1)))⟫_ℂ

theorem pekarDressingCrossKernel_squareRoot [Countable I]
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0<R)
    (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) (y : Spatial.EuclideanSpace3) :
    pekarDressingCrossKernel b bF α P R hR L hL Γ y=
      ⟪tensorEmbedding volume (pekarDressingCrossScalar R hR y)
          (ordinaryFieldHalfMap (momentumDressedPekarField α P) (numberGraphToFormGraph Γ)),
        (relativeFiberTranslation b P (pekarCoherentDisplacement α P) y).compLpL 2 volume
          (pekarSquareRootResponse bF L hL Γ)⟫_ℂ := by
  unfold pekarDressingCrossKernel
  rw [pekarCorrectionPhysicalSobolev_value_cutoff,
    pekarTranslatedCorrection_pairing_squareRoot,electronOperatorAmplification_tensor]
  rfl

theorem pekarDressingCrossKernel_reversed [Countable I]
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (P : Spatial.EuclideanSpace3) (R : ℝ) (hR : 0<R)
    (L : ℝ) (hL : 0<L) (Γ : PhononNumberGraph) (y : Spatial.EuclideanSpace3) :
    pekarDressingCrossKernel b bF α P R hR L hL Γ y=
      conj (pekarPhysicalElectronPairing b α P (-y)
        (pekarSquareRootResponse bF L hL Γ)
        (tensorEmbedding volume (pekarDressingCrossScalar R hR y)
          (ordinaryFieldHalfMap (momentumDressedPekarField α P) (numberGraphToFormGraph Γ)))) := by
  rw [pekarDressingCrossKernel_squareRoot,relativeFiberTranslation_electron_inner_neg]
  rfl

def pekarDressingCrossDampingConstant (n : ℕ) : ℝ :=
  4*pekarSquareRootResponseDampingConstant (pekarTrialNumberDamping n)*
    numberDampedFieldConstant (pekarTrialNumberDamping n)*pekarDressedFieldNormBound

theorem pekarDressingCrossDampingConstant_nonneg (n : ℕ) :
    0≤pekarDressingCrossDampingConstant n := by
  unfold pekarDressingCrossDampingConstant
  positivity [pekarSquareRootResponseDampingConstant_nonneg (pekarTrialNumberDamping_pos n).le,
    numberDampedFieldConstant_nonneg (pekarTrialNumberDamping_pos n).le,
    pekarDressedFieldNormBound_nonneg]

/-- Both Fock factors are explicit number-damped vectors, with a uniform
radius for the actual selected finite excitation family. The electron
cancellation factor is retained before localization. -/
theorem pekarSelectedDressingCross_damping_bound [Countable I]
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n : ℕ) :
    ∃ c : ℝ,0<c ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (L : ℝ) (hL : 0<L),1≤L →
      ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η) (v : Fin (n+1)→ℂ)
      (R : ℝ) (hR : 0<R) (α : ℝ),1≤α → ∀ P y : Spatial.EuclideanSpace3,
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      ‖pekarDressingCrossKernel b bF α P R hR L hL (a.numberTrialMap v) y‖≤
        pekarDressingCrossDampingConstant n*
          Real.exp (-c*α^2*min (‖y‖^2) 1)*‖pekarDressingCrossScalar R hR y‖*
            ‖a.physicalVector v‖^2 := by
  let r:=pekarTrialNumberDamping n
  have hr0 : 0<r := pekarTrialNumberDamping_pos n
  have hr1 : r<1 := pekarTrialNumberDamping_lt_one n
  obtain ⟨c,hc,hkernel⟩ := pekarElectronWeyl_damping_bound b r (by rw [abs_of_pos hr0];exact hr1)
  refine ⟨c,hc,fun bF L hL hL1 ε η a v R hR α hα P y hP => ?_⟩
  obtain ⟨z,hz,hnz⟩ := a.physicalVector_damping_preimage v
  have hΓ : numberDomainEmbedding 1 zero_le_one (a.numberTrialMap v)=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0];nlinarith) z := by
    rw [a.numberTrialMap_embedding]
    exact hz
  have hh : numberDomainEmbedding (1/2) (by norm_num) (numberGraphToFormGraph (a.numberTrialMap v))=
      numberDamping (r*r) (by rw [abs_mul,abs_of_pos hr0];nlinarith) z := by
    rw [numberGraphToFormGraph_embedding]
    exact hΓ
  let q:=pekarDressingCrossScalar R hR y
  let f:=momentumDressedPekarField α P
  let U:=tensorEmbedding volume q (numberDampedFieldPreimage r hr0.le hr1 f z)
  let V:=pekarSquareRootResponseDampingPreimage bF L hL r hr0.le hr1 z
  have hUeq : (numberDamping r (by rw [abs_of_pos hr0];exact hr1.le)).compLpL 2 volume U=
      tensorEmbedding volume q (ordinaryFieldHalfMap f (numberGraphToFormGraph (a.numberTrialMap v))) := by
    change amplify volume (numberDamping r _) (tensorEmbedding volume q _) = _
    rw [amplify_tensor,numberDampedFieldPreimage_identity r hr0 hr1 f z _ hh]
  have h:=hkernel α P (-y) y V U
  rw [pekarSquareRootResponseDampingPreimage_identity bF L hL r hr0 hr1 z _ hΓ,
    hUeq,norm_neg] at h
  rw [pekarDressingCrossKernel_reversed,Complex.norm_conj,pekarPhysicalElectronPairing_norm,neg_neg]
  apply h.trans
  have hV : ‖V‖≤2*pekarSquareRootResponseDampingConstant r*‖a.physicalVector v‖ :=
    (pekarSquareRootResponseDampingPreimage_norm bF L hL hL1 r hr0.le hr1 z).trans
      ((mul_le_mul_of_nonneg_left hnz (pekarSquareRootResponseDampingConstant_nonneg hr0.le)).trans_eq (by ring))
  have hU : ‖U‖≤2*numberDampedFieldConstant r*pekarDressedFieldNormBound*‖q‖*‖a.physicalVector v‖ := by
    dsimp only [U]
    rw [tensorEmbedding_apply,simpleTensor_norm]
    apply (mul_le_mul_of_nonneg_left (numberDampedFieldPreimage_norm r hr0.le hr1 f z) (norm_nonneg q)).trans
    have hf : ‖f‖≤pekarDressedFieldNormBound := momentumDressedPekarField_physical_norm hα P hP
    have hprod:=mul_le_mul (mul_le_mul_of_nonneg_left hf (numberDampedFieldConstant_nonneg hr0.le)) hnz
      (norm_nonneg z) (mul_nonneg (numberDampedFieldConstant_nonneg hr0.le) pekarDressedFieldNormBound_nonneg)
    exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg q)).trans_eq (by ring)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hV (Real.exp_pos _).le) hU
    (norm_nonneg U) (by positivity [pekarSquareRootResponseDampingConstant_nonneg hr0.le])).trans_eq
      (by dsimp only [pekarDressingCrossDampingConstant,r,q];ring)

end Spatial
