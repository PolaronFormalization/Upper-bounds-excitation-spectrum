import ExcitationUpperBound.Fock.CenteredDensityCutoffSymbols
import ExcitationUpperBound.Fiber.OriginalConfigurationMultiplierNorm
import StrongCoupling.Spatial.Probability.EmpiricalDensityKernels
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

theorem integral_scaledEmpiricalConfigurationMeasure {n : ℕ} (α : ℝ)
    (Y : Spatial.Bosons.Coordinates n) (g : Spatial.EuclideanSpace3 → ℝ) :
    (∫ y, g y ∂scaledEmpiricalConfigurationMeasure α Y) = α⁻¹ ^ 2 * ∑ i, g (Y i) := by
  rw [scaledEmpiricalConfigurationMeasure, empiricalConfigurationMeasure,
    integral_smul_nnreal_measure,
    integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp only [integral_dirac, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg α)), inv_pow]

theorem centeredEmpiricalDensity_ae_cutoff (g : Spatial.EuclideanSpace3 → ℝ)
    (α r : ℝ) (N : ℕ) (u : Spatial.Bosons.ElectronPhononSpace) (hu : (cutoff Spatial.Bosons.Sector N).compLp u = u) :
    (fun cfg : OriginalConfiguration => (∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - r) =ᵐ[originalConfigurationMeasure u]
      (fun cfg => centeredDensityCutoffSymbol g α r N cfg.1 cfg.2) := by
  filter_upwards [originalConfigurationMeasure_ae_cutoff u N hu] with cfg hc
  rw [integral_scaledEmpiricalConfigurationMeasure, centeredDensityCutoffSymbol, if_pos hc]

/-- Literal centered empirical variance equals the original bounded cutoff
multiplier norm. All repeated indices and the vacuum remain in the formula. -/
theorem originalEmpiricalDensity_variance_cutoff_norm (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (α r : ℝ) (N : ℕ) (u : Spatial.Bosons.ElectronPhononSpace) (hu : (cutoff Spatial.Bosons.Sector N).compLp u = u) :
    Integrable (fun cfg : OriginalConfiguration =>
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - r| ^ 2) (originalConfigurationMeasure u) ∧
    (∫ cfg : OriginalConfiguration,
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - r| ^ 2 ∂originalConfigurationMeasure u) =
      ‖(centeredDensityCutoffAction g hg C hC hb α r N).compLp u‖ ^ 2 := by
  let m := centeredDensityCutoffSymbol g α r N
  let hm := centeredDensityCutoffSymbol_measurable g hg α r N
  let A := centeredDensityCutoffBound α r C N
  have hA : 0 ≤ A := centeredDensityCutoffBound_nonneg α r C hC N
  let hB := centeredDensityCutoffSymbol_bound g C hC hb α r N
  let hP := centeredDensityCutoffSymbol_perm g α r N
  have hs : ∀ cfg : OriginalConfiguration, |(m cfg.1 cfg.2) ^ 2| ≤ A ^ 2 := by
    intro cfg
    rw [abs_of_nonneg (sq_nonneg (m cfg.1 cfg.2))]
    have h := (sq_le_sq₀ (abs_nonneg (m cfg.1 cfg.2)) hA).mpr (hB cfg.1 cfg.2)
    simpa only [sq_abs] using h
  have hi := originalConfigurationMeasure_integrable u (fun cfg => (m cfg.1 cfg.2) ^ 2)
    ((originalConfiguration_measurable (fun cfg : OriginalConfiguration => m cfg.1 cfg.2) hm).pow_const 2) (A ^ 2) hs
  have he := centeredEmpiricalDensity_ae_cutoff g α r N u hu
  have heq : (fun cfg : OriginalConfiguration =>
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - r| ^ 2) =ᵐ[originalConfigurationMeasure u]
      (fun cfg => (m cfg.1 cfg.2) ^ 2) := he.mono (fun cfg h => by
        change (∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - r = m cfg.1 cfg.2 at h
        change |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - r| ^ 2 = (m cfg.1 cfg.2) ^ 2
        rw [h, sq_abs])
  refine ⟨hi.congr heq.symm, ?_⟩
  exact (integral_congr_ae heq).trans
    (originalConfigurationMeasure_boundedFockAction_norm_sq m hm A hA hB hP u)

end Spatial.Analysis
