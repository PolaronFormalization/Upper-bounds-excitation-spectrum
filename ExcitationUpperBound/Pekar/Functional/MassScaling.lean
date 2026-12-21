import ExcitationUpperBound.Pekar.Functional.MassRescaling
import ExcitationUpperBound.Pekar.NegativeEnergy
import Mathlib.Analysis.Normed.Group.Bounded

/-! Exact source mass infima and strict binding. The two inequalities use the
source rescaling at m and 1/m on the actual nonempty bounded-below constraints. -/
noncomputable section
open Set
namespace Spatial.Analysis

theorem pekarMassEnergy_zero : pekarMassEnergy 0 = 0 := by
  have he : pekarElectronEnergy (0 : SobolevWeakSpace 1) = 0 := by
    have h := pekarElectronEnergy_real_smul (0 : ℝ) pekarUnitTrial
    simpa using h
  apply le_antisymm
  · exact (pekarMassEnergy_le (u := 0) (by simp)).trans_eq he
  · simpa using (pekarMassEnergy_lower_bound (m := 0) (by rfl))

theorem pekarMassEnergy_scaling (m : ℝ) (hm : 0 < m) :
    pekarMassEnergy m = m ^ 3 * pekarMassEnergy 1 := by
  have hp : 0 < m ^ 3 := pow_pos hm _
  apply le_antisymm
  · have hdiv : pekarMassEnergy m / m ^ 3 ≤ pekarMassEnergy 1 := by
      apply le_pekarMassEnergy (by norm_num)
      intro u hu
      have hmass : ‖(pekarMassRescale m hm u).val (SobolevMultiIndex.zero 1)‖ ^ 2 = m := by
        rw [pekarMassRescale_mass, hu, mul_one]
      have h := pekarMassEnergy_le hmass
      rw [pekarMassRescale_energy] at h
      exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using h)
    have h := (div_le_iff₀ hp).mp hdiv
    simpa only [mul_comm] using h
  · apply le_pekarMassEnergy hm.le
    intro u hu
    have hmass : ‖(pekarMassRescale m⁻¹ (inv_pos.mpr hm) u).val
        (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 := by
      rw [pekarMassRescale_mass, hu, inv_mul_cancel₀ hm.ne']
    have h := pekarMassEnergy_le hmass
    rw [pekarMassRescale_energy] at h
    have h' := mul_le_mul_of_nonneg_left h hp.le
    have hc : m ^ 3 * ((m⁻¹) ^ 3 * pekarElectronEnergy u) = pekarElectronEnergy u := by
      field_simp [hm.ne']
    simpa only [hc] using h'

theorem pekarMassEnergy_strict_binding {m : ℝ} (hm : 0 < m) (hm1 : m < 1) :
    pekarMassEnergy 1 < pekarMassEnergy m + pekarMassEnergy (1 - m) := by
  rw [pekarMassEnergy_scaling m hm, pekarMassEnergy_scaling (1 - m) (sub_pos.mpr hm1)]
  have hp : 0 < m * (1 - m) := mul_pos hm (sub_pos.mpr hm1)
  have hn : m * (1 - m) * pekarMassEnergy 1 < 0 :=
    mul_neg_of_pos_of_neg hp pekarMassEnergy_one_neg
  have he : m ^ 3 * pekarMassEnergy 1 + (1 - m) ^ 3 * pekarMassEnergy 1 =
      pekarMassEnergy 1 - 3 * (m * (1 - m) * pekarMassEnergy 1) := by ring
  rw [he]
  linarith

lemma pekar_unit_sobolev_norm_sq_le (u : SobolevWeakSpace 1) {E : ℝ}
    (hm : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1) (he : pekarElectronEnergy u ≤ E) :
    ‖u‖ ^ 2 ≤ 1 + 2 * E + pekarCoercivityConstant ^ 2 := by
  have h := pekar_sobolev_norm_sq_le u
  have h6 : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hm]
    norm_num
  rw [hm, h6, mul_one] at h
  linarith

/-- In particular every normalized sequence with a uniform upper energy bound
is bounded in the original H¹ norm, as required of minimizing sequences. -/
theorem pekar_unit_energy_bounded_sobolev (u : ℕ → SobolevWeakSpace 1) {E : ℝ}
    (hm : ∀ n, ‖(u n).val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (he : ∀ n, pekarElectronEnergy (u n) ≤ E) : Bornology.IsBounded (Set.range u) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨2 + 2 * E + pekarCoercivityConstant ^ 2, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h := pekar_unit_sobolev_norm_sq_le (u n) (hm n) (he n)
  nlinarith [sq_nonneg (‖u n‖ - 1)]

end Spatial.Analysis
