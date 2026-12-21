import ExcitationUpperBound.Energy.Product.ProductEnergyEstimate
import ExcitationUpperBound.Energy.Cross.CrossEnergyEstimate
import ExcitationUpperBound.Energy.Correction.CorrectionEnergyEstimate
import ExcitationUpperBound.Energy.CenteredTrialExpansion
import ExcitationUpperBound.Variational.ThreeTermNumeratorBound

/-! Complete physical numerator estimate for the actual corrected trial.
All three analytic estimates concern the unchanged singular Hamiltonian. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency.types false
namespace Spatial
open Bosons Analysis
open scoped InnerProductSpace
variable {I J : Type*} [Countable I]

/-- The complete physical corrected numerator, with no unproved analytic premises. -/
theorem correctedNumerator_bound (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (n : ℕ) {σ : ℝ} (hσ : 0<σ) :
    ∃ C : ℝ,0≤C ∧ ∀ (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
      (α : ℝ) (hα : 1≤α) (ε η : ℝ) (a : PekarCutoffTrialSelection n α ε η)
      (v : Fin (n+1)→ℂ) (P : Spatial.EuclideanSpace3),
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α →
      let S:=a.correctedTrialMap b bF α P α (zero_lt_one.trans_le hα) (zero_lt_one.trans_le hα)
      SpatialVariational.energy (fiberHamiltonianForm b α hα P) (S v)-
        (pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass))*‖(S v).val‖^2≤
      (pekarGaussianNormalization/α^3)*α^(-2:ℝ)*
        (numberQuadraticEnergy (pekarCutoffComplexBasis α) (pekarCutoffResponseWeight α)
          (a.trialMap v)-(3/2)*‖a.physicalVector v‖^2)+
        C*α^(-11/2+σ)*‖a.physicalVector v‖^2 := by
  obtain ⟨CE,hCE,hE⟩ := productEnergy_bound b n hσ
  obtain ⟨CG,hCG,hG⟩ := crossEnergy_bound (I := I) b n hσ
  obtain ⟨CK,hCK,hK⟩ := correctionEnergy_bound (I := I) b n hσ
  refine ⟨CE+2*CG+CK,by positivity,?_⟩
  intro bF α hα ε η a v P hP
  dsimp only
  have hα0 : 0<α := zero_lt_one.trans_le hα
  have he:=hE α hα ε η a v P hP
  have hg:=hG bF α hα ε η a v P hP
  have hk:=hK bF α hα ε η a v P hP
  dsimp only at he hg hk
  have hnum:=corrected_numerator_le_of_three_errors
    (show 0≤α⁻¹ by positivity) he hg hk
  have hform : numberGraphFormInclusion (a.numberTrialMap v)=a.trialMap v :=
    finiteSqueezedNumberTrialMap_form a.basis a.weight a.weight_lt_one a.occupation v
  have hexp:=correctedPekarTrialMap_centered_energy_expansion b bF α hα P α hα0 α hα0
    (a.numberTrialMap v) (pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass))
  dsimp only at hexp
  rw [hform] at hexp
  change SpatialVariational.energy (fiberHamiltonianForm b α hα P)
      (a.correctedTrialMap b bF α P α hα0 hα0 v)-
    (pekarMassEnergy 1+‖P‖^2/(2*α^4*landauPekarMass))*
      ‖(a.correctedTrialMap b bF α P α hα0 hα0 v).val‖^2=_ at hexp
  rw [hexp]
  apply hnum.trans_eq
  have hp : α⁻¹^2=α^(-2:ℝ) := by
    rw [Real.rpow_neg hα0.le,Real.rpow_two,inv_pow]
  have herr:=corrected_numerator_error_power α σ CE CG CK (‖a.physicalVector v‖^2) hα0
  rw [hp]
  unfold numberQuadraticEnergy
  linarith only [herr]

end Spatial
