import ExcitationUpperBound.Pekar.Functional.MassScaling

/-! A genuine normalized minimizing sequence for the exact Pekar functional,
with its original H¹ bound, obtained from the proved proper infimum. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Spatial.Analysis

theorem exists_pekar_minimizing_sequence : ∃ u : ℕ → SobolevWeakSpace 1,
    (∀ n, ‖(u n).val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1) ∧
    Tendsto (fun n => pekarElectronEnergy (u n)) atTop (𝓝 (pekarMassEnergy 1)) ∧
    Bornology.IsBounded (Set.range u) := by
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hs : (pekarElectronEnergy '' {u : SobolevWeakSpace 1 |
      ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1}).Nonempty :=
    (pekarMassConstraint_nonempty (m := 1) (by norm_num)).image pekarElectronEnergy
  have hex (n : ℕ) : ∃ u : SobolevWeakSpace 1,
      ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 ∧
      pekarElectronEnergy u < pekarMassEnergy 1 + ε n := by
    have hh : pekarMassEnergy 1 < pekarMassEnergy 1 + ε n := by linarith [hε n]
    obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := exists_lt_of_csInf_lt hs hh
    exact ⟨u, hu, he⟩
  choose u hu he using hex
  have ht : Tendsto (fun n => pekarElectronEnergy (u n) - pekarMassEnergy 1)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun n => sub_nonneg.mpr (pekarMassEnergy_le (hu n)))
      (fun n => show pekarElectronEnergy (u n) - pekarMassEnergy 1 ≤ ε n from by
        linarith [he n])
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨u, hu, ?_, ?_⟩
  · simpa only [sub_add_cancel, zero_add] using ht.add_const (pekarMassEnergy 1)
  · apply pekar_unit_energy_bounded_sobolev u hu (E := pekarMassEnergy 1 + 1)
    intro n
    have hbound : ε n ≤ 1 := by
      dsimp [ε]
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [he n]

end Spatial.Analysis
