import ExcitationUpperBound.ExcitationEnergies

/-!
# Internal occupations for the cutoff trial spaces

Use the ordered occupations of the shared Bogoliubov theory, including its
choice within a degenerate eigenspace. The cutoff estimates need the sum
written with the spatial frequencies, which agree mode by mode.
-/

noncomputable section
set_option autoImplicit false

namespace Spatial.Analysis
open StrongCoupling.Bogoliubov

abbrev PekarOccupation := Occupation
def pekarOccupationNumber (m : PekarOccupation) : ℕ := m.sum (fun _ k => k)
abbrev pekarOrderedOccupation := orderedOccupation

/-- Energy in the coordinates used by the finite-mode trial states. -/
def pekarOccupationEnergy (m : PekarOccupation) : ℝ :=
  m.sum (fun j k => pekarInternalModeFrequency j * k)

lemma pekarOccupationEnergy_nonneg (m : PekarOccupation) : 0 ≤ pekarOccupationEnergy m :=
  Finsupp.sum_nonneg (fun j _ => mul_nonneg (le_of_lt (pekarInternalModeFrequency_pos j)) (Nat.cast_nonneg _))

lemma pekarOccupationEnergy_number_bounds (m : PekarOccupation) :
    internalHessianFrequency * pekarOccupationNumber m ≤ pekarOccupationEnergy m ∧
      pekarOccupationEnergy m ≤ pekarOccupationNumber m := by
  classical
  change _ ≤ ∑ j ∈ m.support, pekarInternalModeFrequency j * (m j : ℝ) ∧ _
  have hn : (pekarOccupationNumber m : ℝ) = ∑ j ∈ m.support, (m j : ℝ) := by
    simp [pekarOccupationNumber, Finsupp.sum]
  rw [hn, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (pekarInternalModeFrequency_ge_gap j) (Nat.cast_nonneg _))
  · exact Finset.sum_le_sum (fun j _ => by
      simpa using mul_le_mul_of_nonneg_right (le_of_lt (pekarInternalModeFrequency_lt_one j)) (Nat.cast_nonneg (m j)))

theorem occupationEnergy_eq : pekarOccupationEnergy = occupationEnergy := by
  funext m
  unfold pekarOccupationEnergy occupationEnergy
  rw [ExcitationUpperBound.internalModeFrequency_eq]

def pekarOccupationLevel (n : ℕ) : ℝ := pekarOccupationEnergy (pekarOrderedOccupation n)

theorem _root_.ExcitationUpperBound.occupationLevel_eq (n : ℕ) :
    pekarOccupationLevel n = occupationLevel n := by
  rw [pekarOccupationLevel, occupationEnergy_eq] <;> rfl

lemma pekarOrderedOccupation_injective : Function.Injective pekarOrderedOccupation :=
  orderedOccupation_injective

lemma pekarOccupationLevel_lt_one (n : ℕ) : pekarOccupationLevel n < 1 := by
  rw [ExcitationUpperBound.occupationLevel_eq]
  exact occupationLevel_lt_one n

lemma pekarOccupationLevel_monotone : Monotone pekarOccupationLevel := by
  rw [show pekarOccupationLevel = occupationLevel from funext ExcitationUpperBound.occupationLevel_eq]
  exact occupationLevel_monotone

lemma pekarOccupationLevel_le_unused (n : ℕ) (m : PekarOccupation)
    (hm : ∀ k < n, pekarOrderedOccupation k ≠ m) :
    pekarOccupationLevel n ≤ pekarOccupationEnergy m := by
  rw [ExcitationUpperBound.occupationLevel_eq, occupationEnergy_eq]
  exact occupationLevel_le_unused n m hm

lemma pekarOrderedOccupation_finite_mode_cutoff (n : ℕ) :
    ∃ M : ℕ, ∀ k < n, (pekarOrderedOccupation k).support ⊆ Finset.range M :=
  orderedOccupation_finite_mode_cutoff n

end Spatial.Analysis
