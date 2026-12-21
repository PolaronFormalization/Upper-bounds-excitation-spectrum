import ExcitationUpperBound.Pekar.Orbit.OrbitInvariance
import ExcitationUpperBound.Pekar.Minimizers.MinimizerCompactness

/-! Strong compactness modulo the now-verified unique minimizer orbit, on
exactly the original H¹ graph. The reference remains an arbitrary actual
normalized minimizer, rather than a second chosen object. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

/-- Every original normalized minimizing sequence has a subsequence which,
after translations and one constant phase, converges strongly in H¹ to any
fixed original normalized minimizer. -/
theorem pekar_minimizing_sequence_compactness_modulo_orbit
    (ψ : SobolevWeakSpace 1)
    (hψmass : ‖ψ.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (hψenergy : pekarElectronEnergy ψ = pekarMassEnergy 1)
    (v : ℕ → SobolevWeakSpace 1)
    (hmass : ∀ n, ‖(v n).val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : Tendsto (fun n => pekarElectronEnergy (v n)) atTop (𝓝 (pekarMassEnergy 1))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (θ : ℝ) (q : ℕ → Spatial.EuclideanSpace3),
      Tendsto (fun n => Complex.exp ((θ : ℂ) * Complex.I) •
        sobolevTranslation 1 (q n) (v (σ n))) atTop (𝓝 ψ) := by
  obtain ⟨σ, hσ, q, w, hwmass, hwenergy, ht⟩ :=
    pekar_minimizing_sequence_compactness v hmass henergy
  obtain ⟨θ, a, hw⟩ := pekar_minimizers_sobolev_translation_phase w ψ
    hwmass hwenergy hψmass hψenergy
  have hphase : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have he : (((-θ : ℝ) : ℂ) * Complex.I) + (θ : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    rw [he, Complex.exp_zero]
  have hlimit : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) •
      sobolevTranslation 1 (-a) w = ψ := by
    rw [hw, (sobolevTranslation 1 (-a)).map_smul,
      sobolevTranslation_neg_left, smul_smul, hphase, one_smul]
  have htrans := ((sobolevTranslation 1 (-a)).continuous.tendsto w).comp ht
  have hstrong := (tendsto_const_nhds
    (x := Complex.exp (((-θ : ℝ) : ℂ) * Complex.I))).smul htrans
  rw [hlimit] at hstrong
  refine ⟨σ, hσ, -θ, (fun n => -a + q n), ?_⟩
  simpa only [Function.comp_def, sobolevTranslation_add] using hstrong

end Spatial.Analysis
