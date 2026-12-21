import ExcitationUpperBound.Pekar.Electron.ElectronNullspace
import ExcitationUpperBound.Pekar.Electron.ElectronFormSplitting
import ExcitationUpperBound.Analysis.Sobolev.SobolevLocalSubsequence
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneIndices

/-! The actual electron ground-state gap, derived from compactness and the
proved full-H¹ nullspace rather than supplied as an analytic hypothesis. -/
noncomputable section
open MeasureTheory Filter Metric
open scoped Topology InnerProductSpace
namespace Spatial.Analysis

theorem exists_pekarElectronPotential_pairing_bound (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Spatial.OnePhonon,
      |⟪pekarPotentialMul u f, f⟫_ℝ| ≤ C * ‖f‖ ^ 2 := by
  obtain ⟨B, _, hB⟩ := exists_pekar_complex_minimizer_potential_derivative_bounds
    u hmass henergy 2 (by norm_num)
  have hb : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖pekarCoulombPotential u x‖ ≤ B (SobolevMultiIndex.zero 2) :=
    Eventually.of_forall (hB (SobolevMultiIndex.zero 2))
  let hm := (pekarCoulombPotential_continuous u).measurable
  let M : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
    boundedMultiplier (E := ℂ) (μ := (volume : Measure Spatial.EuclideanSpace3))
      (pekarCoulombPotential u) hm hb
  have hM (f : Spatial.OnePhonon) : pekarPotentialMul u f = M f := by
    apply Lp.ext
    have hh := boundedMultiplier_ae (pekarCoulombPotential u) hm hb f
    exact (pekarPotentialMul_ae u f).trans (by simpa only [smul_eq_mul] using hh)
  refine ⟨‖M‖, ContinuousLinearMap.opNorm_nonneg M, ?_⟩
  intro f
  rw [hM]
  calc
    |⟪M f, f⟫_ℝ| ≤ ‖M f‖ * ‖f‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖M‖ * ‖f‖) * ‖f‖ := mul_le_mul_of_nonneg_right (M.le_opNorm f) (norm_nonneg _)
    _ = ‖M‖ * ‖f‖ ^ 2 := by ring

/-- Normalized sequences with a uniform electron form bound are genuinely
bounded in the original H¹ graph norm. -/
theorem pekarElectronForm_normalized_sublevel_bounded (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) (A : ℝ) :
    ∃ B : ℝ, ∀ h : SobolevWeakSpace 1,
      ‖h.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 → pekarElectronForm u h ≤ A → ‖h‖ ≤ B := by
  obtain ⟨C, hC, hb⟩ := exists_pekarElectronPotential_pairing_bound u hmass henergy
  refine ⟨Real.sqrt (max (A + C + 1) 0), ?_⟩
  intro h hm ha
  have hpot := (le_abs_self ⟪pekarPotentialMul u (h.val (SobolevMultiIndex.zero 1)),
    h.val (SobolevMultiIndex.zero 1)⟫_ℝ).trans (hb _)
  rw [hm, mul_one] at hpot
  rw [pekarElectronForm_eq_potential] at ha
  have hn := sobolevOrderOne_norm_sq h
  have hT : sobolevGradientNorm h ^ 2 ≤ A + C := by
    rw [hm] at ha
    have he := pekarMassEnergy_one_neg
    nlinarith
  have hsq : ‖h‖ ^ 2 ≤ max (A + C + 1) 0 := by
    rw [hn, hm]
    exact (by linarith : 1 + sobolevGradientNorm h ^ 2 ≤ A + C + 1).trans (le_max_left _ _)
  exact (Real.le_sqrt (norm_nonneg _) (le_max_right _ _)).mpr hsq

end Spatial.Analysis
