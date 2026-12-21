import ExcitationUpperBound.Analysis.Radial.RadialPowerIntegrals
import StrongCoupling.Spatial.Analysis.FourierIntegralCompatibility
import ExcitationUpperBound.Analysis.SmoothConvolution

/-! The singular Coulomb Fourier multiplier is L¹ for actual L¹∩L² data.
No L² membership of the limiting inverse-square multiplier is asserted. -/
noncomputable section
open MeasureTheory Filter Set Metric
namespace Spatial.Analysis

private lemma inverse_square_memLp_two_outside_unitBall :
    MemLp (fun k : Spatial.EuclideanSpace3 => (‖k‖⁻¹) ^ 2) 2
      ((volume : Measure Spatial.EuclideanSpace3).restrict (ball 0 1)ᶜ) := by
  obtain ⟨C, hC, htail⟩ := exterior_power_integrable_bound 4 (by norm_num)
  have hi4 : IntegrableOn (fun k : Spatial.EuclideanSpace3 => ‖k‖ ^ (-(4 : ℝ)))
      (ball 0 1)ᶜ volume := by
    apply ((htail (1 / 2) (by norm_num)).1).mono_set
    intro k hk
    have hn : 1 ≤ ‖k‖ := le_of_not_gt (fun h => hk (mem_ball_zero_iff.mpr h))
    change (1 / 2 : ℝ) < ‖k‖
    linarith
  have hm : Measurable (fun k : Spatial.EuclideanSpace3 => (‖k‖⁻¹) ^ (2 : ℕ)) :=
    measurable_norm.fun_inv.pow_const 2
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable.restrict).mpr
  have he (k : Spatial.EuclideanSpace3) : ‖k‖ ^ (-(4 : ℝ)) = ((‖k‖⁻¹) ^ 2) ^ 2 := by
    norm_num [inv_pow, pow_mul]
    <;> ring
  change Integrable (fun k : Spatial.EuclideanSpace3 => ‖k‖ ^ (-(4 : ℝ)))
    ((volume : Measure Spatial.EuclideanSpace3).restrict (ball 0 1)ᶜ) at hi4
  rw [show (fun k : Spatial.EuclideanSpace3 => ‖k‖ ^ (-(4 : ℝ))) =
    (fun k => ((‖k‖⁻¹) ^ 2) ^ 2) from funext he] at hi4
  exact hi4

/-- The physical Fourier integral of an actual L¹∩L² density can be multiplied
by the totalized inverse-square radius to give a genuine integrable function. -/
theorem integrable_inverse_sq_physicalFourierIntegral
    (ρ : Spatial.EuclideanSpace3 → ℂ) (h1 : Integrable ρ volume)
    (h2 : MemLp ρ 2 volume) :
    Integrable (fun k => ((‖k‖⁻¹) ^ 2 : ℝ) • physicalFourierIntegral ρ k) volume := by
  let F := physicalFourierIntegral ρ
  let C := dilationAmplitude (2 * Real.pi) * ∫ x, ‖ρ x‖
  have hF (k : Spatial.EuclideanSpace3) : ‖F k‖ ≤ C :=
    physicalFourierIntegral_norm_bound ρ h1 k
  have hm : AEStronglyMeasurable
      (fun k : Spatial.EuclideanSpace3 => ((‖k‖⁻¹) ^ 2 : ℝ) • F k) volume := by
    have hK : Measurable (fun k : Spatial.EuclideanSpace3 => (‖k‖⁻¹) ^ (2 : ℕ)) :=
      measurable_norm.fun_inv.pow_const 2
    simpa only [Pi.smul_def'] using hK.aestronglyMeasurable.smul
      (physicalFourierIntegral_continuous ρ h1).aestronglyMeasurable
  obtain ⟨Cnear, hCnear, hnear⟩ := interior_power_integrable_bound 2 (by norm_num) (by norm_num)
  have hlocal : IntegrableOn
      (fun k : Spatial.EuclideanSpace3 => ((‖k‖⁻¹) ^ 2 : ℝ) • F k) (ball 0 1) volume := by
    apply (((hnear 1 (by norm_num)).1).const_mul C).mono' hm.restrict
    exact Eventually.of_forall (fun k => by
      change ‖((‖k‖⁻¹) ^ 2 : ℝ) • F k‖ ≤ C * ‖k‖ ^ (-(2 : ℝ))
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      have he : ‖k‖ ^ (-(2 : ℝ)) = (‖k‖⁻¹) ^ 2 := by norm_num [inv_pow]
      rw [he]
      exact (mul_le_mul_of_nonneg_left (hF k) (sq_nonneg _)).trans_eq (mul_comm _ _))
  have hfar : IntegrableOn
      (fun k : Spatial.EuclideanSpace3 => ((‖k‖⁻¹) ^ 2 : ℝ) • F k) (ball 0 1)ᶜ volume := by
    have hp : Integrable (fun k : Spatial.EuclideanSpace3 =>
        (((‖k‖⁻¹) ^ 2 : ℝ) : ℂ) * F k)
        ((volume : Measure Spatial.EuclideanSpace3).restrict (ball 0 1)ᶜ) :=
      inverse_square_memLp_two_outside_unitBall.ofReal.integrable_mul
        ((physicalFourierIntegral_memLp ρ h1 h2).restrict _)
    exact hp.congr (Eventually.of_forall (fun k => by
      change ((((‖k‖⁻¹) ^ 2 : ℝ) : ℂ) * F k) = ((‖k‖⁻¹) ^ 2 : ℝ) • F k
      rw [Complex.real_smul]))
  simpa only [union_compl_self, integrableOn_univ] using hlocal.union hfar

/-- The same integrable multiplier on the actual unitary image of the given
density class; the ordinary Fourier identification is used only on L¹∩L². -/
theorem integrable_inverse_sq_physicalFourierUnitary
    (ρ : Spatial.EuclideanSpace3 → ℂ) (h1 : Integrable ρ volume)
    (h2 : MemLp ρ 2 volume) :
    Integrable (fun k => ((‖k‖⁻¹) ^ 2 : ℝ) • physicalFourierUnitary (h2.toLp ρ) k) volume := by
  apply (integrable_inverse_sq_physicalFourierIntegral ρ h1 h2).congr
  filter_upwards [physicalFourierIntegral_compat ρ h1 h2] with k hk
  exact congrArg (fun z : ℂ => ((‖k‖⁻¹) ^ 2 : ℝ) • z) hk

end Spatial.Analysis
