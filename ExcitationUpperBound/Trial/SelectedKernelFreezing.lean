import ExcitationUpperBound.Trial.SelectedEnergyTranslations
import ExcitationUpperBound.Trial.Squeezing.FiniteSqueezedFieldLocalization

/-! Quantitative removal of the actual relative phase and Fock translation
after the physical number and field insertions. All constants are uniform
on the concrete selected squeezed trial spaces. -/

noncomputable section
set_option maxHeartbeats 500000

namespace Spatial

open Analysis Bosons
open scoped InnerProductSpace BigOperators

def pekarWeylFreezingBound (c C D p q L α : ℝ) (P y : Spatial.EuclideanSpace3) : ℝ :=
  (C*(Real.sqrt L*‖y‖)^p)^q *
    (2*D*Real.exp (-c*α^2*min (‖y‖^2) 1))^(1-q) +
  pekarPhaseCubicConstant*‖P‖*‖y‖^3*D*Real.exp (-c*α^2*min (‖y‖^2) 1)

theorem pekarPhysicalWeylPairing_freezing_bound {J : Type*}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) {α c C D p q L B : ℝ}
    (hα : α≠0) (hC : 0≤C) (hD : 0≤D) (hB : 0≤B) (hq : 0≤q) (hq1 : q≤1)
    (P y : Spatial.EuclideanSpace3) (u v : Spatial.Bosons.BosonicFockSpace)
    (hsmall : ‖fockTranslation b₀ y u-u‖*‖v‖≤C*(Real.sqrt L*‖y‖)^p*B)
    (hkernel : ∀ z : Spatial.EuclideanSpace3,
      ‖⟪u,fockTranslation b₀ z (Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) v)⟫_ℂ‖≤
        D*Real.exp (-c*α^2*min (‖y‖^2) 1)*B) :
    ‖pekarPhysicalWeylPairing b₀ α P y u v-
      ⟪u,Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) v⟫_ℂ‖≤
      pekarWeylFreezingBound c C D p q L α P y*B := by
  let E := Real.exp (-c*α^2*min (‖y‖^2) 1)
  let z := ⟪u,fockTranslation b₀ (-y) (Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) v)⟫_ℂ
  let w := ⟪u,Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) v⟫_ℂ
  have hs : ‖z-w‖≤(C*(Real.sqrt L*‖y‖)^p)*B :=
    (fockTranslation_weyl_pairing_difference b₀ y _ u v).trans hsmall
  have hl : ‖z-w‖≤(2*D*E)*B := by
    have hz := hkernel (-y)
    have hw := hkernel 0
    rw [fockTranslation_zero] at hw
    exact ((norm_sub_le z w).trans (add_le_add hz hw)).trans_eq (by ring)
  have hi := le_geometric_interpolation
    (mul_nonneg hC (Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) _))
    (show 0≤2*D*E by positivity) hB hq hq1 hs hl
  have hp := (pekarRelativeWeylKernel_phase_error b₀ hα P y u v).trans
    (mul_le_mul_of_nonneg_left (hkernel (-y)) (by positivity [pekarPhaseCubicConstant_nonneg]))
  have ht := norm_sub_le_norm_sub_add_norm_sub (pekarPhysicalWeylPairing b₀ α P y u v) z w
  exact (ht.trans (add_le_add hp hi)).trans_eq (by
    dsimp only [pekarWeylFreezingBound,E]
    ring)

theorem pekarSelectedNumberPairing_freezing {J : Type*}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n r : ℕ) (hr : 0<r) {q : ℝ} (hq : 0≤q) (hq1 : q≤1) :
    ∃ c : ℝ, 0<c ∧ ∃ C : ℝ, 0≤C ∧ ∀ L : ℝ, 1≤L →
      ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η) (v : Fin (n+1) → ℂ)
      (α : ℝ), 0<α → ∀ P y : Spatial.EuclideanSpace3,
      ‖pekarPhysicalWeylPairing b₀ α P y (numberDomainNumber (a.numberTrialMap v)) (a.physicalVector v)-
        ⟪numberDomainNumber (a.numberTrialMap v),
          Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) (a.physicalVector v)⟫_ℂ‖≤
      pekarWeylFreezingBound c C (4*numberDampingHalfConstant (pekarTrialNumberDamping n))
        (1-(1:ℝ)/(r:ℝ)) q L α P y*‖a.physicalVector v‖^2 := by
  obtain ⟨c,hc,hkernel⟩ := pekarSelectedTrial_number_gaussian_bound b₀ n
  obtain ⟨C,hC,htrans⟩ := pekarSelectedTrial_number_translation_bound n r hr
  refine ⟨c,hc,C,hC,?_⟩
  intro L hL ε η a v α hα P y
  apply pekarPhysicalWeylPairing_freezing_bound b₀ hα.ne' hC
    (mul_nonneg (by norm_num) (numberDampingHalfConstant_nonneg _)) (sq_nonneg _) hq hq1
  · exact (mul_le_mul_of_nonneg_right (htrans L hL ε η a b₀ v y) (norm_nonneg _)).trans_eq (by ring)
  · intro z
    exact (hkernel L ε η a v v α P y z).trans_eq (by ring)

theorem pekarSelectedContractedFieldPairing_freezing {J : Type*}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n r : ℕ) (hr : 0<r) {q : ℝ} (hq : 0≤q) (hq1 : q≤1) :
    ∃ c : ℝ, 0<c ∧ ∃ C : ℝ, 0≤C ∧ ∀ L : ℝ, 1≤L →
      ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η) (v : Fin (n+1) → ℂ)
      (α : ℝ), 0<α → ∀ P y : Spatial.EuclideanSpace3, ‖y‖≤1 →
      let u := ordinaryFieldHalfMap (pekarContractedField y) (a.trialMap v)
      ‖pekarPhysicalWeylPairing b₀ α P y u (a.physicalVector v)-
        ⟪u,Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) (a.physicalVector v)⟫_ℂ‖≤
      pekarWeylFreezingBound c C
        (4*numberDampedFieldConstant (pekarTrialNumberDamping n)*pekarContractedFieldLocalConstant)
        (1-(1/2:ℝ)/(r:ℝ)) q L α P y*(‖y‖*‖a.physicalVector v‖^2) := by
  obtain ⟨c,hc,hkernel⟩ := finiteSqueezedTrial_field_gaussian_bound b₀
    pekarTrialSqueezingGap_pos pekarResponseTraceBound_nonneg (pekarTrialParticleBound n)
  obtain ⟨C,hC,htrans⟩ := pekarSelectedTrial_contractedField_translation_bound n r hr
  have hD : 0≤numberDampedFieldConstant (pekarTrialNumberDamping n) :=
    numberDampedFieldConstant_nonneg (pekarTrialNumberDamping_pos n).le
  refine ⟨c,hc,C,hC,?_⟩
  intro L hL ε η a v α hα P y hy
  dsimp only
  apply pekarPhysicalWeylPairing_freezing_bound b₀ hα.ne' hC
    (by positivity [pekarContractedFieldLocalConstant_nonneg]) (by positivity) hq hq1
  · exact (mul_le_mul_of_nonneg_right (htrans L hL ε η a b₀ v y hy) (norm_nonneg _)).trans_eq (by ring)
  · intro z
    have h := hkernel a.squeezedModes.card (n+1) a.Complement a.basis a.weight a.weight_lt_one
      a.weight_nonneg a.weight_gap a.weight_trace a.occupation a.occupation_number v v α P y z (pekarContractedField y)
    have hm := mul_le_mul_of_nonneg_left (pekarContractedField_local_norm y hy)
      (show 0≤4*numberDampedFieldConstant (pekarTrialNumberDamping n)*
        Real.exp (-c*α^2*min (‖y‖^2) 1)*‖a.physicalVector v‖^2 by positivity)
    apply h.trans
    change _≤(4*numberDampedFieldConstant (pekarTrialNumberDamping n)*pekarContractedFieldLocalConstant)*
      Real.exp (-c*α^2*min (‖y‖^2) 1)*(‖y‖*‖a.physicalVector v‖^2)
    convert! hm using 1 <;>
      simp only [pekarTrialNumberDamping,PekarCutoffTrialSelection.physicalVector,
        PekarCutoffTrialSelection.trialMap] <;> ring

theorem pekarSelectedImaginaryFieldPairing_freezing {J : Type*}
    (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (n r : ℕ) (hr : 0<r) {q : ℝ} (hq : 0≤q) (hq1 : q≤1) :
    ∃ c : ℝ, 0<c ∧ ∃ C : ℝ, 0≤C ∧ ∀ L : ℝ, 1≤L →
      ∀ (ε η : ℝ) (a : PekarCutoffTrialSelection n L ε η) (v : Fin (n+1) → ℂ)
      (α : ℝ), 0<α → ∀ P y : Spatial.EuclideanSpace3,
      ‖P‖≤Real.sqrt (2*landauPekarMass)*α → ‖y‖≤1 →
      let u := ordinaryFieldHalfMap
        (Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y)) (a.trialMap v)
      ‖pekarPhysicalWeylPairing b₀ α P y u (a.physicalVector v)-
        ⟪u,Spatial.Bosons.weylUnitary ((α:ℂ) • pekarRelativeField α P y) (a.physicalVector v)⟫_ℂ‖≤
      pekarWeylFreezingBound c C (4*numberDampedFieldConstant (pekarTrialNumberDamping n))
        (1-(1/2:ℝ)/(r:ℝ)) q L α P y*(α⁻¹*‖a.physicalVector v‖^2) := by
  obtain ⟨c,hc,hkernel⟩ := finiteSqueezedTrial_field_gaussian_bound b₀
    pekarTrialSqueezingGap_pos pekarResponseTraceBound_nonneg (pekarTrialParticleBound n)
  obtain ⟨C,hC,htrans⟩ := pekarSelectedTrial_imaginaryField_translation_bound n r hr
  have hD : 0≤numberDampedFieldConstant (pekarTrialNumberDamping n) :=
    numberDampedFieldConstant_nonneg (pekarTrialNumberDamping_pos n).le
  refine ⟨c,hc,C,hC,?_⟩
  intro L hL ε η a v α hα P y hP hy
  dsimp only
  apply pekarPhysicalWeylPairing_freezing_bound b₀ hα.ne' hC (by positivity) (by positivity) hq hq1
  · exact (mul_le_mul_of_nonneg_right (htrans L hL ε η a b₀ v α hα P y hP hy)
      (norm_nonneg _)).trans_eq (by ring)
  · intro z
    have h := hkernel a.squeezedModes.card (n+1) a.Complement a.basis a.weight a.weight_lt_one
      a.weight_nonneg a.weight_gap a.weight_trace a.occupation a.occupation_number v v α P y z
      (Complex.I • hessianRealFieldInclusion (pekarImaginaryFieldCoefficient α P y))
    have hm := mul_le_mul_of_nonneg_left (pekarImaginaryFieldCoefficient_physical_norm hα P y hP)
      (show 0≤4*numberDampedFieldConstant (pekarTrialNumberDamping n)*
        Real.exp (-c*α^2*min (‖y‖^2) 1)*‖a.physicalVector v‖^2 by positivity)
    apply h.trans
    change _≤(4*numberDampedFieldConstant (pekarTrialNumberDamping n))*
      Real.exp (-c*α^2*min (‖y‖^2) 1)*(α⁻¹*‖a.physicalVector v‖^2)
    convert! hm using 1 <;>
      simp only [pekarTrialNumberDamping,PekarCutoffTrialSelection.physicalVector,
        PekarCutoffTrialSelection.trialMap] <;> ring

end Spatial
