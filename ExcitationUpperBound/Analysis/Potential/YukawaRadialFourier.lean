import ExcitationUpperBound.Analysis.Potential.YukawaFourierRotation

/-! The radial integration step of the actual Yukawa Fourier calculation. -/
noncomputable section
open MeasureTheory Set Filter
namespace Spatial.Analysis

lemma integrable_yukawa_phase {μ : ℝ} (hμ : 0 < μ)
    (k : Spatial.EuclideanSpace3) :
    Integrable (fun x => physicalPhase k x * (yukawaKernel μ x : ℂ)) volume := by
  have hi := Complex.ofRealCLM.integrable_comp (yukawaKernel_integrable hμ)
  exact hi.bdd_mul (continuous_physicalPhase k).aestronglyMeasurable
    (Eventually.of_forall (fun x => (physicalPhase_norm k x).le))

lemma integral_yukawa_phase_axis_radial {μ : ℝ} (hμ : 0 < μ) (ρ : ℝ) :
    (∫ x, physicalPhase (ρ • momentumAxis 2) x * (yukawaKernel μ x : ℂ)) =
      ∫ r in Ioi (0 : ℝ),
        ((r ^ 2 * yukawaRadialProfile μ r *
          (4 * Real.pi * Real.sinc (r * ρ)) : ℝ) : ℂ) := by
  rw [integral_spatialPolarChart_eq_iterated _ (integrable_yukawa_phase hμ _)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  have he : (∫ u in Ioo (-1 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi,
      (r ^ 2 : ℝ) • (physicalPhase (ρ • momentumAxis 2) (spatialPolarPoint r u θ) *
        (yukawaKernel μ (spatialPolarPoint r u θ) : ℂ))) =
      ((r ^ 2 * yukawaRadialProfile μ r : ℝ) : ℂ) *
        (∫ u in Ioo (-1 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi,
          physicalPhase (ρ • momentumAxis 2) (spatialPolarPoint r u θ)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    dsimp only
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro θ hθ
    dsimp only
    rw [yukawaKernel, norm_spatialPolarPoint hr hu hθ]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp only [smul_eq_mul]
    push_cast
    ac_rfl
  rw [he, integral_polar_axis_phase]
  push_cast
  ring

lemma yukawa_radial_sinc_eq {μ r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    r ^ 2 * yukawaRadialProfile μ r * (4 * Real.pi * Real.sinc (r * ρ)) =
      ρ⁻¹ * (Real.exp (-(Real.sqrt μ * r)) * Real.sin (ρ * r)) := by
  rw [yukawaRadialProfile, Real.sinc_of_ne_zero (mul_ne_zero hr.ne' hρ.ne')]
  field_simp [hr.ne', hρ.ne', Real.pi_ne_zero]

theorem integral_yukawa_phase_axis {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) :
    (∫ x, physicalPhase (ρ • momentumAxis 2) x * (yukawaKernel μ x : ℂ)) =
      (((ρ ^ 2 + μ)⁻¹ : ℝ) : ℂ) := by
  rw [integral_yukawa_phase_axis_radial hμ]
  have he : (∫ r in Ioi (0 : ℝ),
      ((r ^ 2 * yukawaRadialProfile μ r * (4 * Real.pi * Real.sinc (r * ρ)) : ℝ) : ℂ)) =
      ∫ r in Ioi (0 : ℝ),
        ((ρ⁻¹ * (Real.exp (-(Real.sqrt μ * r)) * Real.sin (ρ * r)) : ℝ) : ℂ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [yukawa_radial_sinc_eq hr hρ]
  rw [he, integral_complex_ofReal, integral_const_mul,
    Real.integral_exp_neg_mul_sin (Real.sqrt_pos.mpr hμ), Real.sq_sqrt hμ.le]
  congr 1
  field_simp [hρ.ne']
  <;> ring

end Spatial.Analysis
