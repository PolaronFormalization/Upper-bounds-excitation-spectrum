import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingTail
import ExcitationUpperBound.Bogoliubov.Modes.FiniteModeSelection

/-! Finite whole-eigenspace squeezing selections and the literal embedding
of a prescribed finite list into their finite coordinate set. -/

noncomputable section
open scoped BigOperators Classical
namespace Spatial.Bosons
variable {I : Type*} {q : ℕ}

/-- A finite response selection with a prescribed excitation list, a
uniform Hessian gap, and a controlled omitted vacuum energy. -/
structure FiniteResponseTrialSelection (I : Type*) (d : I → ℝ) (q : ℕ)
    (ν : Fin q → ℝ) (β δ ε η : ℝ) where
  squeezedModes : Finset I
  positive : ∀ i∈squeezedModes, 0<d i
  gap : ∀ i : I, β≤1-d i
  excitation : Fin q ↪ Fin squeezedModes.card
  responseBound : ∀ j : Fin q, δ≤d (squeezedModes.equivFin.symm (excitation j)).val
  frequencyBound : ∀ j : Fin q,
    responseFrequency (d (squeezedModes.equivFin.symm (excitation j)).val)≤ν j+ε
  spectralThreshold : ∃ ρ : ℝ, 0<ρ ∧ ∀ i, i∈squeezedModes ↔ ρ≤d i
  vacuumTail : (∑' i : FiniteModeComplement squeezedModes, squeezingVacuumExcess (d i.val))≤η

theorem exists_finite_squeezing_selection (d : I → ℝ)
    (hd : ∀ i, 0≤d i) (hd1 : ∀ i, d i≤1) (hs : Summable d)
    (selected : Finset I) (hselected : ∀ i∈selected, 0<d i) {η : ℝ} (hη : 0<η) :
    ∃ s : Finset I, selected⊆s ∧ (∀ i∈s, 0<d i) ∧
      (∃ ρ : ℝ, 0<ρ ∧ ∀ i, i∈s ↔ ρ≤d i) ∧
      (∑' i : FiniteModeComplement s, squeezingVacuumExcess (d i.val))<η := by
  obtain ⟨ρ,hρ,hfin,hsel,htail⟩ :=
    exists_finite_spectral_squeezing_tail d hd hd1 hs selected hselected hη
  let s := hfin.toFinset
  have hmem (i : I) : i∈s ↔ ρ≤d i := hfin.mem_toFinset
  refine ⟨s,fun i hi => (hmem i).2 (hsel i hi),
    fun i hi => hρ.trans_le ((hmem i).1 hi),⟨ρ,hρ,hmem⟩,?_⟩
  have heq : (∑' i : FiniteModeComplement s, squeezingVacuumExcess (d i.val))=
      ∑' i : {i //d i<ρ}, squeezingVacuumExcess (d i.val) := by
    let e : FiniteModeComplement s ≃ {i //d i<ρ} :=
      Equiv.subtypeEquivRight (fun i => by rw [hmem i,not_le])
    exact e.tsum_eq (fun i => squeezingVacuumExcess (d i.val))
  exact heq.trans_lt htail

/-- Actual distinct selected modes have distinct finite coordinates. -/
def finiteSelectionEmbedding (s : Finset I) (e : Fin q ↪ I) (he : ∀ j, e j∈s) :
    Fin q ↪ Fin s.card where
  toFun j := s.equivFin ⟨e j,he j⟩
  inj' := by
    intro i j hij
    apply e.injective
    exact congrArg Subtype.val (s.equivFin.injective hij)

@[simp] theorem finiteSelectionEmbedding_value (s : Finset I) (e : Fin q ↪ I)
    (he : ∀ j, e j∈s) (j : Fin q) :
    (s.equivFin.symm (finiteSelectionEmbedding s e he j)).val=e j := by
  change (s.equivFin.symm (s.equivFin ⟨e j,he j⟩)).val=e j
  rw [Equiv.symm_apply_apply]

end Spatial.Bosons
