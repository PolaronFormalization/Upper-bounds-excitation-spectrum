import ExcitationUpperBound.Pekar.Nonvanishing
import ExcitationUpperBound.Pekar.Minimizers.CenteredCompactness
import ExcitationUpperBound.Pekar.CubeTranslation
import ExcitationUpperBound.Pekar.MinimizingSequence

/-! Existence and compactness modulo translations of all normalized Pekar
minimizing sequences, on the original complex H¹ graph. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Spatial.Analysis

/-- Every normalized minimizing sequence has a subsequence which, after actual
H¹ translations, converges strongly to a normalized minimizer. -/
theorem pekar_minimizing_sequence_compactness
    (v : ℕ → SobolevWeakSpace 1)
    (hmass : ∀ n, ‖(v n).val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : Tendsto (fun n => pekarElectronEnergy (v n)) atTop (𝓝 (pekarMassEnergy 1))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ q : ℕ → Spatial.EuclideanSpace3,
      ∃ u : SobolevWeakSpace 1, ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 ∧
        pekarElectronEnergy u = pekarMassEnergy 1 ∧
        Tendsto (fun n => sobolevTranslation 1 (q n) (v (σ n))) atTop (𝓝 u) := by
  obtain ⟨E, hE⟩ := (Metric.isBounded_range_of_tendsto _ henergy).exists_norm_le
  have hvbound : Bornology.IsBounded (range v) :=
    pekar_unit_energy_bounded_sobolev v hmass (E := E) (fun n =>
      (le_abs_self (pekarElectronEnergy (v n))).trans
        (by simpa only [Real.norm_eq_abs] using hE _ (mem_range_self n)))
  obtain ⟨B, hB⟩ := hvbound.exists_norm_le
  have hnorm (n : ℕ) : ‖v n‖ ≤ B := hB _ (mem_range_self n)
  obtain ⟨η, hη, σ, hσ, a, ha⟩ := exists_pekar_nonvanishing_cubes v B hnorm
    pekarMassEnergy_one_neg henergy
  let w (n : ℕ) := sobolevTranslation 1 (-pekarLatticeCorner (a n)) (v (σ n))
  have hwbound (n : ℕ) : ‖w n‖ ≤ B := by
    simpa only [w, sobolevTranslation_norm] using hnorm (σ n)
  have hwmass (n : ℕ) : ‖(w n).val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 := by
    simpa only [w, sobolevTranslation_coordinate, LinearIsometry.norm_map] using hmass (σ n)
  have hwenergy : Tendsto (fun n => pekarElectronEnergy (w n)) atTop (𝓝 (pekarMassEnergy 1)) := by
    simpa only [w, pekarElectronEnergy_translation, Function.comp_def] using henergy.comp hσ.tendsto_atTop
  have hwcube (n : ℕ) : η ≤ ∫ x in pekarLatticeCube 0,
      ‖(w n).val (SobolevMultiIndex.zero 1) x‖ ^ 2 := by
    exact (ha n).trans_eq (pekar_cube_mass_center (a n) (v (σ n))).symm
  obtain ⟨τ, hτ, u, humass, huenergy, hstrong⟩ :=
    pekar_centered_compactness_of_integral w hwbound hwmass hwenergy hη hwcube
  exact ⟨σ ∘ τ, hσ.comp hτ, (fun n => -pekarLatticeCorner (a (τ n))),
    u, humass, huenergy, hstrong⟩

/-- Existence follows from a genuine minimizing sequence for the proper
constrained infimum, with no assumed minimizer record. -/
theorem exists_pekar_minimizer : ∃ u : SobolevWeakSpace 1,
    ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 ∧ pekarElectronEnergy u = pekarMassEnergy 1 := by
  obtain ⟨v, hmass, henergy, hbound⟩ := exists_pekar_minimizing_sequence
  obtain ⟨σ, hσ, q, u, humass, huenergy, ht⟩ :=
    pekar_minimizing_sequence_compactness v hmass henergy
  exact ⟨u, humass, huenergy⟩

end Spatial.Analysis
