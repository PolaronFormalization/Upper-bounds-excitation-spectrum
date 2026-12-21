import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffFrequencyComparison
import ExcitationUpperBound.Bogoliubov.OccupationLevels
import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffHalfTrace
import ExcitationUpperBound.Bogoliubov.Modes.FiniteOccupationTransport
import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingSelection
import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingTraceEnergy

/-! Concrete finite trial selections for the first n+1 actual internal
occupation energies. The finite excitation support is fixed before the
cutoff is chosen; the additional squeezed vacuum modes may vary freely. -/

noncomputable section
open scoped InnerProductSpace BigOperators Classical
set_option maxRecDepth 4000
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace Spatial.Analysis
open Spatial.Bosons

/-- A fixed original-mode cutoff containing all first n+1 occupations. -/
def pekarTrialOccupationModeCount (n : ℕ) : ℕ :=
  Classical.choose (pekarOrderedOccupation_finite_mode_cutoff (n+1))

theorem pekarTrialOccupation_support (n : ℕ) (k : Fin (n+1)) :
    (pekarOrderedOccupation k.val).support⊆Finset.range (pekarTrialOccupationModeCount n) :=
  Classical.choose_spec (pekarOrderedOccupation_finite_mode_cutoff (n+1)) k.val k.isLt

/-- Only this fixed particle count enters all number moments. -/
def pekarTrialParticleBound (n : ℕ) : ℕ :=
  Finset.univ.sup (fun k : Fin (n+1) => pekarOccupationNumber (pekarOrderedOccupation k.val))

theorem pekarTrialOccupation_number_le (n : ℕ) (k : Fin (n+1)) :
    pekarOccupationNumber (pekarOrderedOccupation k.val)≤pekarTrialParticleBound n :=
  Finset.le_sup (f := fun k : Fin (n+1) => pekarOccupationNumber (pekarOrderedOccupation k.val))
    (Finset.mem_univ k)

/-- A uniform positive response lower bound on the finitely excited modes. -/
def pekarTrialExcitedResponseBound (n : ℕ) : ℝ :=
  internalResponseEigenvalue (pekarTrialOccupationModeCount n)/2

theorem pekarTrialExcitedResponseBound_pos (n : ℕ) : 0<pekarTrialExcitedResponseBound n :=
  div_pos (internalResponseEigenvalue_pos _) (by norm_num)

/-- The fixed large-cutoff Hessian gap used by every squeezing estimate. -/
def pekarTrialSqueezingGap : ℝ := internalHessianFrequency^2/2

theorem pekarTrialSqueezingGap_pos : 0<pekarTrialSqueezingGap := by
  unfold pekarTrialSqueezingGap
  exact div_pos (sq_pos_of_pos internalHessianFrequency_pos) (by norm_num)

/-- The actual cutoff response specialization of finite spectral selection. -/
abbrev PekarCutoffTrialSelection (n : ℕ) (L ε η : ℝ) :=
  FiniteResponseTrialSelection (PekarCutoffFieldModeIndex L) (pekarCutoffResponseWeight L)
    (pekarTrialOccupationModeCount n) (fun j => pekarInternalModeFrequency j.val)
    pekarTrialSqueezingGap (pekarTrialExcitedResponseBound n) ε η

/-- Every large physical cutoff admits the concrete selections, with
arbitrarily small omitted squeezed-vacuum energy. -/
theorem pekarCutoffTrialSelection_exists (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ L₀ : ℝ, 1≤L₀ ∧ ∀ L : ℝ, L₀≤L → ∀ η : ℝ, 0<η →
      Nonempty (PekarCutoffTrialSelection n L (C/Real.sqrt L) η) := by
  obtain ⟨C,hC,hmode⟩ := pekarCutoff_modes_frequency_comparison
  obtain ⟨Lm,hLm,hmodes⟩ := hmode (pekarTrialOccupationModeCount n)
  obtain ⟨Lg,hLg,hgap⟩ := pekarCutoffResponseWeight_uniform_gap
  refine ⟨C,hC,max Lm Lg,hLm.trans (le_max_left _ _),fun L hL η hη => ?_⟩
  obtain ⟨e,he,hespec⟩ := hmodes L ((le_max_left _ _).trans hL)
  let e₀ : Fin (pekarTrialOccupationModeCount n) ↪ PekarCutoffFieldModeIndex L :=
    ⟨fun j => (e j).val,Subtype.val_injective.comp he⟩
  let selected := Finset.univ.image e₀
  have hp (i : PekarCutoffFieldModeIndex L) (hi : i∈selected) :
      0<pekarCutoffResponseWeight L i := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact (e j).property
  obtain ⟨s,hsub,hspos,hthreshold,htail⟩ := exists_finite_squeezing_selection
    (pekarCutoffResponseWeight L) (pekarCutoffResponseWeight_nonneg L)
    (pekarCutoffResponseWeight_le_one L) (pekarCutoffResponseWeight_trace_bound L).1 selected hp hη
  have hes (j : Fin (pekarTrialOccupationModeCount n)) : e₀ j∈s :=
    hsub (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  refine ⟨⟨s,hspos,fun i => hgap L ((le_max_right _ _).trans hL) i,
    finiteSelectionEmbedding s e₀ hes,?_,?_,hthreshold,htail.le⟩⟩
  · intro j
    rw [finiteSelectionEmbedding_value]
    exact (hespec j).1
  · intro j
    rw [finiteSelectionEmbedding_value]
    exact (hespec j).2

namespace PekarCutoffTrialSelection
variable {n : ℕ} {L ε η : ℝ} (a : PekarCutoffTrialSelection n L ε η)

abbrev Complement := PekarSelectedCutoffComplement L a.squeezedModes

def basis : HilbertBasis (Fin a.squeezedModes.card ⊕ a.Complement) ℂ Spatial.OnePhonon :=
  pekarSelectedCutoffBasis L a.squeezedModes

def weight (i : Fin a.squeezedModes.card) : ℝ :=
  pekarSelectedCutoffWeight L a.squeezedModes i

theorem weight_nonneg (i : Fin a.squeezedModes.card) : 0≤a.weight i :=
  pekarSelectedCutoffWeight_nonneg L a.squeezedModes i

theorem weight_gap (i : Fin a.squeezedModes.card) : pekarTrialSqueezingGap≤1-a.weight i :=
  a.gap (a.squeezedModes.equivFin.symm i).val

theorem weight_lt_one (i : Fin a.squeezedModes.card) : a.weight i<1 := by
  have h := a.weight_gap i
  linarith [pekarTrialSqueezingGap_pos]

theorem weight_trace : (∑ i, a.weight i)≤pekarResponseTraceBound :=
  pekarSelectedCutoffWeight_trace_bound L a.squeezedModes

/-- The first n+1 original occupations, transported into distinct actual
cutoff modes and with every complementary mode in its vacuum. -/
def occupation (k : Fin (n+1)) : Fin a.squeezedModes.card ⊕ a.Complement →₀ ℕ :=
  transportedFiniteOccupation a.excitation (pekarOrderedOccupation k.val)

theorem occupation_injective : Function.Injective a.occupation := by
  intro j k h
  apply Fin.ext
  apply pekarOrderedOccupation_injective
  exact transportedFiniteOccupation_injective_on_support a.excitation _ _
    (pekarTrialOccupation_support n j) (pekarTrialOccupation_support n k) h

theorem occupation_vacuum (k : Fin (n+1)) :
    (finiteModeOccupationEquiv a.squeezedModes.card a.Complement (a.occupation k)).2=0 :=
  transportedFiniteOccupation_complement _ _

theorem occupation_number (k : Fin (n+1)) :
    (a.occupation k).sum (fun _ m => m)≤pekarTrialParticleBound n := by
  rw [occupation,transportedFiniteOccupation_number _ _ (pekarTrialOccupation_support n k)]
  exact pekarTrialOccupation_number_le n k

def excitedModes : Finset (Fin a.squeezedModes.card) := Finset.univ.image a.excitation

theorem excitedModes_card : a.excitedModes.card=pekarTrialOccupationModeCount n := by
  rw [excitedModes,Finset.card_image_of_injective _ a.excitation.injective,
    Finset.card_univ,Fintype.card_fin]

theorem occupation_unoccupied (i : Fin a.squeezedModes.card) (hi : i∉a.excitedModes)
    (k : Fin (n+1)) : a.occupation k (Sum.inl i)=0 := by
  apply transportedFiniteOccupation_unoccupied
  rintro ⟨j,rfl⟩
  exact hi (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)

theorem excitedModes_response_bound (i : Fin a.squeezedModes.card) (hi : i∈a.excitedModes) :
    pekarTrialExcitedResponseBound n≤a.weight i := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact a.responseBound j

/-- The one-sided frequency comparison suffices on the entire fixed
occupation list, including all multiplicities. -/
theorem occupation_energy_le (hε : 0≤ε) (k : Fin (n+1)) :
    (∑ i, responseFrequency (a.weight i)*
      ((finiteModeOccupationEquiv a.squeezedModes.card a.Complement (a.occupation k)).1 i : ℝ))≤
      pekarOccupationLevel n+ε*(pekarTrialParticleBound n : ℝ) := by
  rw [occupation,transportedFiniteOccupation_frequency_sum]
  have hsum := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin (pekarTrialOccupationModeCount n)))) =>
    mul_le_mul_of_nonneg_right (a.frequencyBound j)
      (Nat.cast_nonneg ((pekarOrderedOccupation k.val) j.val) : (0:ℝ)≤_))
  have henergy := occupation_sum_first_modes (pekarOrderedOccupation k.val)
    (pekarTrialOccupation_support n k) (fun j m => pekarInternalModeFrequency j*(m:ℝ))
    (fun _ => by simp)
  have hnumber : (∑ j : Fin (pekarTrialOccupationModeCount n),
      ((pekarOrderedOccupation k.val) j.val : ℝ))=
      (pekarOccupationNumber (pekarOrderedOccupation k.val) : ℝ) := by
    exact_mod_cast occupation_sum_first_modes (pekarOrderedOccupation k.val)
      (pekarTrialOccupation_support n k) (fun _ m => m) (fun _ => rfl)
  simp_rw [add_mul] at hsum
  rw [Finset.sum_add_distrib,← Finset.mul_sum,henergy,hnumber] at hsum
  apply hsum.trans
  apply add_le_add
  · exact pekarOccupationLevel_monotone (Nat.le_of_lt_succ k.isLt)
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast pekarTrialOccupation_number_le n k) hε

end PekarCutoffTrialSelection
end Spatial.Analysis
