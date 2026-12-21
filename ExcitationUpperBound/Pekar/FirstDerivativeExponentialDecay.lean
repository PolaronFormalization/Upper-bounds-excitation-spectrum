import ExcitationUpperBound.Analysis.Potential.YukawaConvolutionSmoothDerivative
import ExcitationUpperBound.Pekar.ComplexSmoothness

/-! The first-derivative exponential step for the actual Pekar electron.
The base electron estimate is an explicit intermediate hypothesis; no final
exponential theorem or higher-order commutation is assumed here. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace Spatial.Analysis

/-- Replace the L² source representative only inside the actual ordinary
Yukawa integral, by the same smooth electron and its original potential. -/
lemma pekarMinimizerRepresentative_eq_smoothSource_convolution
    (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    pekarMinimizerRepresentative u =
      yukawaConvolution (-3 * pekarMassEnergy 1)
        (fun x => pekarCoulombPotential u x * pekarMinimizerRepresentative u x) := by
  funext x
  change yukawaConvolution (-3 * pekarMassEnergy 1) (pekarPotentialElectron u) x = _
  unfold yukawaConvolution
  apply integral_congr_ae
  filter_upwards [pekarPotentialMul_ae u (u.val (SobolevMultiIndex.zero 1)),
    pekarMinimizerRepresentative_ae u hmass henergy] with y hy hu
  change pekarPotentialElectron u y = pekarCoulombPotential u y *
    u.val (SobolevMultiIndex.zero 1) y at hy
  change (yukawaKernel (-3 * pekarMassEnergy 1) (x - y) : ℂ) * pekarPotentialElectron u y =
    (yukawaKernel (-3 * pekarMassEnergy 1) (x - y) : ℂ) *
      (pekarCoulombPotential u y * pekarMinimizerRepresentative u y)
  rw [hy, hu]

private lemma exists_pekarPotential_uniform_bound (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖pekarCoulombPotential u x‖ ≤ B := by
  obtain ⟨C, hC, hc⟩ := exists_pekar_complex_minimizer_potential_derivative_bounds
    u hmass henergy 2 (by norm_num)
  refine ⟨C (SobolevMultiIndex.zero 2), hC _, ?_⟩
  intro x
  exact hc (SobolevMultiIndex.zero 2) x

/-- From an actual base electron estimate, the exact smooth Pekar source
has that exponent and the first derivative is the differentiated Yukawa
convolution, with no distributional identity used as an assumption. -/
theorem pekarMinimizerRepresentative_first_yukawa_of_exponential
    (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hdec : ∀ x, ‖pekarMinimizerRepresentative u x‖ ≤ C * Real.exp (-a * ‖x‖))
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    fderiv ℝ (pekarMinimizerRepresentative u) x (momentumAxis j) =
      yukawaDirectionalConvolution (-3 * pekarMassEnergy 1) j
        (fun y => pekarCoulombPotential u y * pekarMinimizerRepresentative u y) x := by
  obtain ⟨B, hB, hb⟩ := exists_pekarPotential_uniform_bound u hmass henergy
  let F := fun y => pekarCoulombPotential u y * pekarMinimizerRepresentative u y
  have hF : ContDiff ℝ ∞ F :=
    (pekar_minimizer_potential_contDiff_infty u hmass henergy).mul
      (pekar_complex_minimizer_smooth u hmass henergy).1
  have hFdec (y : Spatial.EuclideanSpace3) : ‖F y‖ ≤
      (B * C) * Real.exp (-a * ‖y‖) := by
    change ‖pekarCoulombPotential u y * pekarMinimizerRepresentative u y‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul (hb y) (hdec y) (norm_nonneg _) hB).trans_eq (by ring)
  exact fderiv_yukawaConvolution_of_differentiable_representative
    pekar_multiplier_mu_pos ha (mul_nonneg hB hC) F hF hFdec
    (pekarMinimizerRepresentative u)
    ((pekar_complex_minimizer_smooth u hmass henergy).1.differentiable (by simp))
    (pekarMinimizerRepresentative_eq_smoothSource_convolution u hmass henergy) j x

/-- Every first coordinate derivative inherits the base exponent. This is
only the derivative step; the base estimate must be proved independently. -/
theorem exists_pekar_first_derivative_exponential_bound (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    {a C : ℝ} (ha : 0 < a) (haμ : a < Real.sqrt (-3 * pekarMassEnergy 1))
    (hC : 0 ≤ C)
    (hdec : ∀ x, ‖pekarMinimizerRepresentative u x‖ ≤ C * Real.exp (-a * ‖x‖)) :
    ∃ D : Fin 3 → ℝ, (∀ j, 0 ≤ D j) ∧ ∀ (j : Fin 3) (x : Spatial.EuclideanSpace3),
      ‖fderiv ℝ (pekarMinimizerRepresentative u) x (momentumAxis j)‖ ≤
        D j * Real.exp (-a * ‖x‖) := by
  obtain ⟨B, hB, hb⟩ := exists_pekarPotential_uniform_bound u hmass henergy
  let F := fun y => pekarCoulombPotential u y * pekarMinimizerRepresentative u y
  have hF : ContDiff ℝ ∞ F :=
    (pekar_minimizer_potential_contDiff_infty u hmass henergy).mul
      (pekar_complex_minimizer_smooth u hmass henergy).1
  have hFdec (y : Spatial.EuclideanSpace3) : ‖F y‖ ≤
      (B * C) * Real.exp (-a * ‖y‖) := by
    change ‖pekarCoulombPotential u y * pekarMinimizerRepresentative u y‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul (hb y) (hdec y) (norm_nonneg _) hB).trans_eq (by ring)
  refine ⟨fun j => (B * C) * ∫ y : Spatial.EuclideanSpace3,
      Real.exp (a * ‖y‖) * ‖fderiv ℝ (yukawaKernel (-3 * pekarMassEnergy 1)) y (momentumAxis j)‖,
    fun j => mul_nonneg (mul_nonneg hB hC) (integral_nonneg (fun _ => by positivity)), ?_⟩
  intro j x
  rw [pekarMinimizerRepresentative_first_yukawa_of_exponential u hmass henergy ha hC hdec]
  exact (yukawaDirectionalConvolution_exponential_bound pekar_multiplier_mu_pos ha haμ
    (mul_nonneg hB hC) F hF.continuous hFdec j x).2

end Spatial.Analysis
