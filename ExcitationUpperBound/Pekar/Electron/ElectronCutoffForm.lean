import ExcitationUpperBound.Trial.Electron.ElectronSobolevGraphMaps
import ExcitationUpperBound.Trial.Electron.ElectronOperatorAmplificationLaws

/-! Exact cutoff electron form identities on the original Bochner H¹
graph, and the inverse-radius commutator bound. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators ContDiff
namespace Spatial.Analysis
variable {I H : Type*} [Countable I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "EH" => Lp H 2 (volume : Measure Spatial.EuclideanSpace3)

theorem pekarElectronVectorSesq_conj_symm (b : HilbertBasis I ℂ H)
    (u : SobolevWeakSpace 1) (hm : ‖u.val (SobolevMultiIndex.zero 1)‖^2=1)
    (he : pekarElectronEnergy u=pekarMassEnergy 1) (G K : ResidualElectronSobolevSpace H) :
    star (pekarElectronVectorSesq b u hm he K G)=pekarElectronVectorSesq b u hm he G K := by
  have h := (pekarElectronVectorSesq_hasSum b u hm he K G).star
  simp only [pekarElectronSesq_conj_symm] at h
  exact h.unique (pekarElectronVectorSesq_hasSum b u hm he G K)

theorem electronAmplifiedCutoff_symmetric (b : HilbertBasis I ℂ H)
    (R : ℝ) (hR : 0<R) (F G : EH) :
    ⟪electronOperatorAmplification b (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR) F,G⟫_ℂ =
      ⟪F,electronOperatorAmplification b (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR) G⟫_ℂ := by
  have hsym : (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR).IsSymmetric :=
    spatialCutoffMultiplier_symmetric R hR
  rw [electronOperatorAmplification_inner_adjoint,hsym.clm_adjoint_eq]

theorem electronAmplifiedPotential_cutoff (b : HilbertBasis I ℂ H)
    (u : SobolevWeakSpace 1) (hm : ‖u.val (SobolevMultiIndex.zero 1)‖^2=1)
    (he : pekarElectronEnergy u=pekarMassEnergy 1)
    (R : ℝ) (hR : 0<R) (F : EH) :
    electronOperatorAmplification b (pekarPotentialCLM u hm he)
      (electronOperatorAmplification b (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR) F) =
    electronOperatorAmplification b (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR)
      (electronOperatorAmplification b (pekarPotentialCLM u hm he) F) := by
  have hcomm : (pekarPotentialCLM u hm he).comp
      (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR)=
      (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR).comp
        (pekarPotentialCLM u hm he) :=
    ContinuousLinearMap.ext (pekarPotentialCLM_cutoff u hm he R hR)
  rw [← ContinuousLinearMap.comp_apply,← electronOperatorAmplification_comp,hcomm,
    electronOperatorAmplification_comp,ContinuousLinearMap.comp_apply]

theorem pekarElectronVectorSesq_cutoff_commutator (b : HilbertBasis I ℂ H)
    (u : SobolevWeakSpace 1) (hm : ‖u.val (SobolevMultiIndex.zero 1)‖^2=1)
    (he : pekarElectronEnergy u=pekarMassEnergy 1)
    (R : ℝ) (hR : 0<R) (G K : ResidualElectronSobolevSpace H) :
    pekarElectronVectorSesq b u hm he (electronSobolevGraphMap b (sobolevCutoffOperator 1 R hR) G) K -
      pekarElectronVectorSesq b u hm he G (electronSobolevGraphMap b (sobolevCutoffOperator 1 R hR) K) =
      ∑ j : Fin 3,
        (⟪electronOperatorAmplification b (spatialCutoffDerivativeMultiplier (sobolevFirstIndex j) R hR)
              (G.val (SobolevMultiIndex.zero 1)),K.val (sobolevFirstIndex j)⟫_ℂ -
          ⟪G.val (sobolevFirstIndex j),
            electronOperatorAmplification b (spatialCutoffDerivativeMultiplier (sobolevFirstIndex j) R hR)
              (K.val (SobolevMultiIndex.zero 1))⟫_ℂ) := by
  simp only [pekarElectronVectorSesq,electronSobolevGraphMap_cutoff_first,
    electronSobolevGraphMap_cutoff_zeroth,inner_add_left,inner_add_right,
    electronAmplifiedPotential_cutoff,electronAmplifiedCutoff_symmetric,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

theorem pekarElectronVectorSesq_cutoff_commutator_bound (b : HilbertBasis I ℂ H)
    (u : SobolevWeakSpace 1) (hm : ‖u.val (SobolevMultiIndex.zero 1)‖^2=1)
    (he : pekarElectronEnergy u=pekarMassEnergy 1)
    (R : ℝ) (hR : 0<R) (G K : ResidualElectronSobolevSpace H) :
    ‖pekarElectronVectorSesq b u hm he (electronSobolevGraphMap b (sobolevCutoffOperator 1 R hR) G) K -
      pekarElectronVectorSesq b u hm he G (electronSobolevGraphMap b (sobolevCutoffOperator 1 R hR) K)‖ ≤
      sobolevCutoffCommutatorConstant * R⁻¹ * ‖G‖ * ‖K‖ := by
  rw [pekarElectronVectorSesq_cutoff_commutator]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j : Fin 3, (2*spatialCutoffDerivativeConstant (sobolevFirstIndex j)*R⁻¹*‖G‖*‖K‖) := by
      apply Finset.sum_le_sum
      intro j _
      apply (norm_sub_le _ _).trans
      have hmul (V : ResidualElectronSobolevSpace H) :
          ‖electronOperatorAmplification b (spatialCutoffDerivativeMultiplier (sobolevFirstIndex j) R hR)
            (V.val (SobolevMultiIndex.zero 1))‖ ≤
            spatialCutoffDerivativeConstant (sobolevFirstIndex j)*R⁻¹*‖V‖ := by
        have hb := (electronOperatorAmplification_norm_le b
          (spatialCutoffDerivativeMultiplier (sobolevFirstIndex j) R hR)).trans
            (spatialCutoffDerivativeMultiplier_opNorm_le (sobolevFirstIndex j) R hR)
        rw [sobolevFirstIndex_degree,pow_one] at hb
        exact ((electronOperatorAmplification b _).le_opNorm _).trans
          (mul_le_mul hb (PiLp.norm_apply_le V.val _) (norm_nonneg _)
            (mul_nonneg (spatialCutoffDerivativeConstant_nonneg _) (inv_nonneg.mpr hR.le)))
      have h₁ := (norm_inner_le_norm (𝕜 := ℂ)
        (electronOperatorAmplification b (spatialCutoffDerivativeMultiplier (sobolevFirstIndex j) R hR)
          (G.val (SobolevMultiIndex.zero 1))) (K.val (sobolevFirstIndex j))).trans
        (mul_le_mul (hmul G) (PiLp.norm_apply_le K.val _) (norm_nonneg _)
          (mul_nonneg (mul_nonneg (spatialCutoffDerivativeConstant_nonneg _)
            (inv_nonneg.mpr hR.le)) (norm_nonneg _)))
      have h₂ := (norm_inner_le_norm (𝕜 := ℂ) (G.val (sobolevFirstIndex j))
        (electronOperatorAmplification b (spatialCutoffDerivativeMultiplier (sobolevFirstIndex j) R hR)
          (K.val (SobolevMultiIndex.zero 1)))).trans
        (mul_le_mul (PiLp.norm_apply_le G.val _) (hmul K) (norm_nonneg _) (norm_nonneg _))
      change _ ≤ spatialCutoffDerivativeConstant (sobolevFirstIndex j)*R⁻¹*‖G‖*‖K‖ at h₁
      change _ ≤ ‖G‖*(spatialCutoffDerivativeConstant (sobolevFirstIndex j)*R⁻¹*‖K‖) at h₂
      nlinarith [h₁,h₂]
    _ = _ := by
      simp only [sobolevCutoffCommutatorConstant,← Finset.sum_mul,← Finset.mul_sum]

variable (u : SobolevWeakSpace 1)
  (hm : ‖u.val (SobolevMultiIndex.zero 1)‖^2=1)
  (he : pekarElectronEnergy u=pekarMassEnergy 1)
  (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : ContDiff ℝ ∞ ρ)
  (hpositive : ∀ x,0<ρ x)
  (hu : u.val (SobolevMultiIndex.zero 1)=ᵐ[volume] fun x => (ρ x : ℂ))
local notation "Rinv" => pekarReducedInverseH1 u hm he ρ hρ hpositive hu

theorem pekarReducedElectronVector_weak_form_left (b : HilbertBasis I ℂ H)
    (F : EH) (G : ResidualElectronSobolevSpace H) :
    pekarElectronVectorSesq b u hm he (electronSobolevAmplification b Rinv F) G =
      ⟪electronOperatorAmplification b (pekarElectronExcitationProjection u) F,
        G.val (SobolevMultiIndex.zero 1)⟫_ℂ := by
  rw [← pekarElectronVectorSesq_conj_symm,pekarReducedElectronVector_weak_form]
  exact inner_conj_symm _ _

/-- The literal localized correction satisfies the full weak equation up
to an explicit O(R⁻¹) H¹ form defect. -/
theorem pekarReducedElectronVector_cutoff_weak_defect (b : HilbertBasis I ℂ H)
    (R : ℝ) (hR : 0<R) (F : EH) (G : ResidualElectronSobolevSpace H) :
    ‖pekarElectronVectorSesq b u hm he
        (electronSobolevAmplification b ((sobolevCutoffOperator 1 R hR).comp Rinv) F) G -
      ⟪electronOperatorAmplification b (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR)
          (electronOperatorAmplification b (pekarElectronExcitationProjection u) F),
        G.val (SobolevMultiIndex.zero 1)⟫_ℂ‖ ≤
      sobolevCutoffCommutatorConstant * R⁻¹ * ‖electronSobolevAmplification b Rinv F‖ * ‖G‖ := by
  have h := pekarElectronVectorSesq_cutoff_commutator_bound b u hm he R hR
    (electronSobolevAmplification b Rinv F) G
  rw [electronSobolevGraphMap_amplification,pekarReducedElectronVector_weak_form_left,
    electronSobolevGraphMap_cutoff_zeroth,← electronAmplifiedCutoff_symmetric] at h
  exact h

end Spatial.Analysis
