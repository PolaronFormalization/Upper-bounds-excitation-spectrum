import ExcitationUpperBound.Pekar.Functional.MassInfimum
import ExcitationUpperBound.Pekar.AttractionPositive
import ExcitationUpperBound.Pekar.Functional.Dilation

/-! The source's normalized negative-energy trial is an actual dilation of
the fixed compact H¹ trial, with no minimizer assumption. -/
noncomputable section
namespace Spatial.Analysis

theorem exists_pekar_unit_negative_energy : ∃ u : SobolevWeakSpace 1,
    ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 ∧ pekarElectronEnergy u < 0 := by
  have hne : pekarUnitTrial ≠ 0 := by
    intro hz
    have h := pekarUnitTrial_mass_norm
    rw [hz] at h
    norm_num at h
  let T := sobolevGradientNorm pekarUnitTrial ^ 2
  let D := ‖pekarDensityField pekarUnitTrial‖ ^ 2
  have hD : 0 < D := pekarDensityField_norm_sq_pos pekarUnitTrial hne
  have hT : 0 ≤ T := sq_nonneg _
  let a := (T + 1) / D
  have ha : 0 < a := div_pos (by linarith) hD
  have haD : a * D = T + 1 := div_mul_cancel₀ _ hD.ne'
  refine ⟨sobolevDilation a ha pekarUnitTrial, ?_, ?_⟩
  · rw [sobolevDilation_mass, pekarUnitTrial_mass_norm]
    norm_num
  · rw [pekarElectronEnergy_dilation]
    change a⁻¹ ^ 2 * T - a⁻¹ * D < 0
    have he : a⁻¹ ^ 2 * T - a⁻¹ * D = a⁻¹ ^ 2 * (T - a * D) := by
      field_simp [ha.ne']
    rw [he]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (inv_pos.mpr ha)) (by rw [haD]; linarith)

theorem pekarMassEnergy_one_neg : pekarMassEnergy 1 < 0 := by
  obtain ⟨u, hm, he⟩ := exists_pekar_unit_negative_energy
  exact (pekarMassEnergy_le hm).trans_lt he

end Spatial.Analysis
