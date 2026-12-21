import ExcitationUpperBound.Bogoliubov.Squeezing.FiniteSqueezingBounds
import ExcitationUpperBound.Fock.WeightedFieldTruncation

/-! Scalar vacuum-tail control by finite response spectral thresholds.

Threshold sets contain every occurrence of a repeated eigenvalue, hence can
be used for squeezing complete eigenspaces.  Zero eigenvalues are allowed.
-/

noncomputable section
open Filter
open scoped Topology BigOperators Classical

namespace Spatial.Bosons

variable {I : Type*}

@[simp] theorem squeezingVacuumExcess_zero : squeezingVacuumExcess 0 = 0 := by
  simp [squeezingVacuumExcess, responseFrequency]

theorem squeezingVacuumExcess_summable (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hd1 : ∀ i, d i ≤ 1) (hs : Summable d) :
    Summable (fun i => squeezingVacuumExcess (d i)) :=
  Summable.of_nonneg_of_le (fun i => squeezingVacuumExcess_nonneg (d i))
    (fun i => squeezingVacuumExcess_le_quarter (hd i) (hd1 i)) (hs.div_const 4)

/-- Every strictly positive response threshold contains only finitely many modes. -/
theorem response_spectral_threshold_finite (d : I → ℝ) (hs : Summable d)
    {ρ : ℝ} (hρ : 0 < ρ) : {i | ρ ≤ d i}.Finite := by
  have h := hs.tendsto_cofinite_zero.eventually (eventually_lt_nhds hρ)
  simpa only [eventually_cofinite, not_lt] using h

private theorem finite_positive_threshold (d : I → ℝ) (s : Finset I) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ i ∈ s, 0 < d i → ρ ≤ d i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨ρ, hρ, hs⟩ := ih
    by_cases hdi : 0 < d i
    · refine ⟨min ρ (d i), lt_min hρ hdi, ?_⟩
      intro j hj hdj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hs j hj hdj)
    · refine ⟨ρ, hρ, ?_⟩
      intro j hj hdj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact False.elim (hdi hdj)
      · exact hs j hj hdj

/-- Any finite list of interacting modes can be included in a finite whole-
eigenvalue threshold with an arbitrarily small omitted vacuum excess. -/
theorem exists_finite_spectral_squeezing_tail
    (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1) (hs : Summable d)
    (selected : Finset I) (hselected : ∀ i ∈ selected, 0 < d i)
    {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ {i | ρ ≤ d i}.Finite ∧
      (∀ i ∈ selected, ρ ≤ d i) ∧
      (∑' i : {i // d i < ρ}, squeezingVacuumExcess (d i)) < η := by
  let f : I → ℝ := fun i => squeezingVacuumExcess (d i)
  have hf : Summable f := squeezingVacuumExcess_summable d hd hd1 hs
  obtain ⟨s, hsmall⟩ := (eventually_atTop.1
    ((tendsto_tsum_compl_atTop_zero f).eventually (eventually_lt_nhds hη)))
  obtain ⟨ρ, hρ, hρle⟩ := finite_positive_threshold d (s ∪ selected)
  refine ⟨ρ, hρ, response_spectral_threshold_finite d hs hρ, ?_, ?_⟩
  · intro i hi
    exact hρle i (Finset.mem_union_right s hi) (hselected i hi)
  · have hpoint (i : I) : {i | d i < ρ}.indicator f i ≤ fieldWeightTail f s i := by
      by_cases his : i ∈ s
      · by_cases hid : d i < ρ
        · have hz : d i = 0 := by
            by_contra hne
            have hp : 0 < d i := lt_of_le_of_ne (hd i) (Ne.symm hne)
            exact (not_lt_of_ge (hρle i (Finset.mem_union_left selected his) hp)) hid
          simp [Set.indicator, fieldWeightTail, his, f, hz]
        · simp [Set.indicator, hid, fieldWeightTail, his]
      · by_cases hid : d i < ρ
        · simp [Set.indicator, hid, fieldWeightTail, his]
        · simp [Set.indicator, hid, fieldWeightTail, his, f, squeezingVacuumExcess_nonneg]
    change (∑' i : {i | d i < ρ}, f i) < η
    rw [tsum_subtype]
    have hle := (hf.indicator _).tsum_le_tsum hpoint
      (fieldWeightTail_summable f (fun i => squeezingVacuumExcess_nonneg (d i)) hf s)
    apply hle.trans_lt
    have hs' := hsmall s le_rfl
    change (∑' i : ↥((s : Set I)ᶜ), f i) < η at hs'
    rw [tsum_subtype ((s : Set I)ᶜ)] at hs'
    exact hs'

end Spatial.Bosons
