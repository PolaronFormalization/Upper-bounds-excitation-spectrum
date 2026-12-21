import ExcitationUpperBound.Trial.Squeezing.FiniteSqueezedTrialEnergy
import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffModeTranslation
import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingTrialMomentum
import ExcitationUpperBound.Fock.PhononTranslationBounds

/-! Actual number and maximal-momentum bounds on the selected n+1-dimensional
Pekar trial spaces. All constants are independent of the number of additional
squeezed vacuum modes and of the physical cutoff. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical
set_option maxRecDepth 4000
set_option maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
namespace Spatial.Analysis
open Spatial.Bosons
namespace PekarCutoffTrialSelection
variable {n : ℕ} {L ε η : ℝ} (a : PekarCutoffTrialSelection n L ε η)

def modeTranslationDerivative (j : Fin 3) (i : Fin a.squeezedModes.card) : Spatial.Bosons.OneBoson :=
  pekarCutoffModeTranslationDerivative L
    (pekarSelectedCutoffPositiveMode L a.squeezedModes a.positive i) j

theorem modeTranslation_hasDerivAt (j : Fin 3) (i : Fin a.squeezedModes.card) :
    HasDerivAt (fun t : ℝ => oneBosonTranslation (t • EuclideanSpace.single j (1:ℝ))
      (a.basis (Sum.inl i))) (a.modeTranslationDerivative j i) 0 := by
  change HasDerivAt (fun t : ℝ => oneBosonTranslation (t • EuclideanSpace.single j (1:ℝ))
      (pekarSelectedCutoffBasis L a.squeezedModes (Sum.inl i))) _ 0
  rw [pekarSelectedCutoffBasis_inl]
  exact pekarCutoffModeTranslation_hasDerivAt L
    (pekarSelectedCutoffPositiveMode L a.squeezedModes a.positive i) j

theorem physicalVector_mem_numberPower (c : Fin (n+1) → ℂ) (r : ℕ) :
    a.physicalVector c∈(Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (r:ℝ)).domain :=
  finiteSqueezedTrialMap_mem_numberPower a.basis a.weight a.weight_lt_one a.occupation c r

theorem physicalVector_numberPower_norm_le (c : Fin (n+1) → ℂ) (r : ℕ) :
    ‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (r:ℝ) ⟨a.physicalVector c,a.physicalVector_mem_numberPower c r⟩‖≤
      (2*finiteSqueezingMomentConstant pekarTrialSqueezingGap pekarResponseTraceBound*
        ((pekarTrialParticleBound n : ℝ)+1))^r*(r.factorial : ℝ)*‖a.physicalVector c‖ :=
  finiteSqueezedTrialMap_numberPower_norm_le a.basis a.weight a.weight_lt_one
    pekarTrialSqueezingGap_pos a.weight_nonneg a.weight_gap a.weight_trace a.occupation
    (pekarTrialParticleBound n) a.occupation_number c r

theorem trialMap_numberHalf_norm_le (c : Fin (n+1) → ℂ) :
    ‖a.trialMap c‖≤finiteSqueezedTrialNumberHalfConstant pekarTrialSqueezingGap
      pekarResponseTraceBound (pekarTrialParticleBound n)*‖a.physicalVector c‖ :=
  finiteSqueezedTrialMap_numberHalf_norm_le a.basis a.weight a.weight_lt_one
    pekarTrialSqueezingGap_pos a.weight_nonneg a.weight_gap a.weight_trace a.occupation
    (pekarTrialParticleBound n) a.occupation_number c

theorem physicalVector_mem_phononMomentum {J : Type*} (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (c : Fin (n+1) → ℂ) (j : Fin 3) : a.physicalVector c∈(phononMomentum b₀ j).domain :=
  finiteSqueezedTrialMap_mem_phononMomentum b₀ a.basis a.weight a.weight_lt_one j
    (a.modeTranslationDerivative j) (a.modeTranslation_hasDerivAt j) a.occupation a.occupation_vacuum c

end PekarCutoffTrialSelection

/-- Uniform weighted columns for the literal selected cutoff modes. -/
theorem pekarTrial_modeTranslation_weighted_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ L : ℝ, 1≤L → ∀ (n : ℕ) (ε η : ℝ)
      (a : PekarCutoffTrialSelection n L ε η) (j : Fin 3),
      (∑ i, a.weight i*‖a.modeTranslationDerivative j i‖^2)≤C*L := by
  obtain ⟨C,hC,h⟩ := pekarCutoffModeTranslationDerivative_weighted_finite
  refine ⟨C,hC,fun L hL n ε η a j => ?_⟩
  let e := pekarSelectedCutoffPositiveMode L a.squeezedModes a.positive
  have he := pekarSelectedCutoffPositiveMode_injective L a.squeezedModes a.positive
  have hb := h L hL (Finset.univ.image e) j
  rw [Finset.sum_image (fun i _ k _ hik => he hik)] at hb
  exact hb

/-- Every actual selected trial vector belongs to the original maximal
momentum domain, with the required uniform sqrt(L) graph bound. -/
theorem pekarFiniteSqueezedTrial_momentum_bound (n : ℕ) :
    ∃ A : ℝ, 0≤A ∧ ∀ L : ℝ, 1≤L → ∀ (ε η : ℝ)
      (a : PekarCutoffTrialSelection n L ε η) {J : Type*} (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
      (c : Fin (n+1) → ℂ),
      (∑ j : Fin 3, ‖phononMomentum b₀ j
        ⟨a.physicalVector c,a.physicalVector_mem_phononMomentum b₀ c j⟩‖)≤
        (A*Real.sqrt L)*‖a.physicalVector c‖ := by
  obtain ⟨C,hC,hcolumns⟩ := pekarTrial_modeTranslation_weighted_bound
  let B := 3*finiteSqueezingMomentumCoefficient pekarTrialSqueezingGap pekarResponseTraceBound
    (pekarTrialParticleBound n)*
    (Real.sqrt ((pekarTrialOccupationModeCount n : ℝ)/pekarTrialExcitedResponseBound n)+
      Real.sqrt pekarResponseTraceBound)
  have hB : 0≤B := mul_nonneg
    (mul_nonneg (by norm_num)
      (finiteSqueezingMomentumCoefficient_nonneg (T := pekarResponseTraceBound)
        pekarTrialSqueezingGap_pos (pekarTrialParticleBound n)))
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨B*Real.sqrt C,mul_nonneg hB (Real.sqrt_nonneg _),fun L hL ε η a J b₀ c => ?_⟩
  obtain ⟨hdom,hbound⟩ := finiteSqueezedTrialMap_momentum_bound b₀ a.basis a.weight a.weight_lt_one
    pekarTrialSqueezingGap_pos a.weight_nonneg a.weight_gap a.weight_trace
    a.modeTranslationDerivative a.modeTranslation_hasDerivAt
    (hcolumns L hL n ε η a) a.occupation a.occupation_vacuum
    (pekarTrialParticleBound n) a.occupation_number a.excitedModes a.occupation_unoccupied
    (pekarTrialExcitedResponseBound_pos n) a.excitedModes_response_bound c
  rw [a.excitedModes_card,Real.sqrt_mul hC] at hbound
  exact hbound.trans_eq (by
    change B*(Real.sqrt C*Real.sqrt L)*‖a.physicalVector c‖=
      (B*Real.sqrt C*Real.sqrt L)*‖a.physicalVector c‖
    ring)

/-- Ambient translations on the actual trial family inherit the same
sqrt(L) coefficient. -/
theorem pekarFiniteSqueezedTrial_translation_bound (n : ℕ) :
    ∃ A : ℝ, 0≤A ∧ ∀ L : ℝ, 1≤L → ∀ (ε η : ℝ)
      (a : PekarCutoffTrialSelection n L ε η) {J : Type*} (b₀ : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
      (c : Fin (n+1) → ℂ) (y : Spatial.EuclideanSpace3),
      ‖fockTranslation b₀ y (a.physicalVector c)-a.physicalVector c‖≤
        (A*Real.sqrt L)*‖y‖*‖a.physicalVector c‖ := by
  obtain ⟨A,hA,h⟩ := pekarFiniteSqueezedTrial_momentum_bound n
  refine ⟨A,hA,fun L hL ε η a J b₀ c y => ?_⟩
  have hb := fockTranslation_momentum_norm_sub_le b₀ (a.physicalVector c)
    (a.physicalVector_mem_phononMomentum b₀ c) y
  exact hb.trans ((mul_le_mul_of_nonneg_right (h L hL ε η a b₀ c) (norm_nonneg y)).trans_eq (by ring))

end Spatial.Analysis
