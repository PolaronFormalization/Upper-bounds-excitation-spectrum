import ExcitationUpperBound.Pekar.Functional.MassScaling

/-! The strict-binding step of minimizer compactness, on the actual Pekar
functional. The analytic splitting lemmas supply the two remainder limits. -/
noncomputable section
open Filter
open scoped Topology
namespace Spatial.Analysis

lemma pekarMassEnergy_scaling_nonneg (m : ℝ) (hm : 0 ≤ m) :
    pekarMassEnergy m = m ^ 3 * pekarMassEnergy 1 := by
  rcases lt_or_eq_of_le hm with hp | he
  · exact pekarMassEnergy_scaling m hp
  · subst m
    simp only [pekarMassEnergy_zero, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_mul]

lemma pekarElectronEnergy_ge_cubic_mass (u : SobolevWeakSpace 1) :
    (‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2) ^ 3 * pekarMassEnergy 1 ≤ pekarElectronEnergy u := by
  have h := pekarMassEnergy_le (u := u) rfl
  rw [pekarMassEnergy_scaling_nonneg _ (sq_nonneg _)] at h
  exact h

lemma pekar_remainder_energy_limit_lower_bound (r : ℕ → SobolevWeakSpace 1)
    {m E : ℝ}
    (hm : Tendsto (fun n => ‖(r n).val (SobolevMultiIndex.zero 1)‖ ^ 2) atTop (𝓝 m))
    (he : Tendsto (fun n => pekarElectronEnergy (r n)) atTop (𝓝 E)) :
    m ^ 3 * pekarMassEnergy 1 ≤ E := by
  have ht := he.sub ((hm.pow 3).mul_const (pekarMassEnergy 1))
  have hnonneg : 0 ≤ E - m ^ 3 * pekarMassEnergy 1 :=
    ge_of_tendsto ht (Eventually.of_forall (fun n =>
      sub_nonneg.mpr (pekarElectronEnergy_ge_cubic_mass (r n))))
  linarith

/-- Once nonvanishing and analytic splitting provide a nonzero weak limit,
strict binding excludes partial mass and identifies its minimizing energy. -/
theorem pekar_no_partial_mass (u : SobolevWeakSpace 1) (r : ℕ → SobolevWeakSpace 1)
    (hu : 0 < ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2)
    (hu1 : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 ≤ 1)
    (hm : Tendsto (fun n => ‖(r n).val (SobolevMultiIndex.zero 1)‖ ^ 2) atTop
      (𝓝 (1 - ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2)))
    (he : Tendsto (fun n => pekarElectronEnergy (r n)) atTop
      (𝓝 (pekarMassEnergy 1 - pekarElectronEnergy u))) :
    ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 ∧ pekarElectronEnergy u = pekarMassEnergy 1 := by
  have hr := pekar_remainder_energy_limit_lower_bound r hm he
  have hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 := by
    rcases lt_or_eq_of_le hu1 with hlt | heq
    · have hs := pekarMassEnergy_strict_binding hu hlt
      have hlow := pekarMassEnergy_le (u := u) rfl
      have hrem : pekarMassEnergy (1 - ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2) ≤
          pekarMassEnergy 1 - pekarElectronEnergy u := by
        rw [pekarMassEnergy_scaling_nonneg _ (sub_nonneg.mpr hu1)]
        exact hr
      linarith
    · exact heq
  refine ⟨hmass, le_antisymm ?_ (pekarMassEnergy_le hmass)⟩
  rw [hmass] at hr
  norm_num at hr
  linarith

end Spatial.Analysis
