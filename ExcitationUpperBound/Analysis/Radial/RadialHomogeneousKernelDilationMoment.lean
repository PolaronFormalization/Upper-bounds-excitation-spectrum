import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelDecay
import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelRankOne
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The source dilation profile R=2q+rq' has the exact signed moment
σ(R)=V(0). Its endpoint and derivative integrability are derived, rather
than imposed as an integration-by-parts premise. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Interval Topology
namespace Spatial.Analysis

def pekarUnitDilationRadialProfile (r : ℝ) : ℝ :=
  2 * pekarUnitChoquardRadialProfile r + r * deriv pekarUnitChoquardRadialProfile r

private lemma unit_square_density_ae :
    sobolevCoulombDensity pekarUnitChoquard =ᵐ[volume]
      (fun x => pekarUnitChoquardRadialProfile ‖x‖ ^ 2) := by
  filter_upwards [pekarUnitChoquard_zeroth_ae] with x hx
  change ‖pekarUnitChoquard.val (SobolevMultiIndex.zero 1) x‖ ^ 2 = _
  rw [hx, pekarUnitChoquardRepresentative_radial_profile, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma pekarUnitChoquardRadial_square_memLp_one :
    MemLp (fun x : Spatial.EuclideanSpace3 => pekarUnitChoquardRadialProfile ‖x‖ ^ 2) 1 volume :=
  (memLp_congr_ae unit_square_density_ae).mp (sobolevCoulombDensity_memLp_one pekarUnitChoquard)

lemma pekarUnitChoquardRadial_square_memLp_three :
    MemLp (fun x : Spatial.EuclideanSpace3 => pekarUnitChoquardRadialProfile ‖x‖ ^ 2) 3 volume :=
  (memLp_congr_ae unit_square_density_ae).mp (sobolevCoulombDensity_memLp_three pekarUnitChoquard)

lemma pekarUnitChoquard_first_square_integrable :
    IntegrableOn (fun r : ℝ => r * pekarUnitChoquardRadialProfile r ^ 2) (Ioi 0) volume :=
  newton_radial_first_integrable (pekarUnitChoquardRadialProfile_continuous.pow 2).measurable
    (fun r hr => sq_nonneg _) pekarUnitChoquardRadial_square_memLp_one
      pekarUnitChoquardRadial_square_memLp_three

lemma pekarUnitChoquardPotential_zero_moment :
    (pekarUnitChoquardPotential 0).re = 4 * Real.pi *
      ∫ r in Ioi (0 : ℝ), r * pekarUnitChoquardRadialProfile r ^ 2 := by
  have hden : (fun y : Spatial.EuclideanSpace3 => (‖pekarUnitChoquardRepresentative y‖ ^ 2 : ℂ)) =
      (fun y => ((pekarUnitChoquardRadialProfile ‖y‖ ^ 2 : ℝ) : ℂ)) := by
    funext y
    rw [pekarUnitChoquardRepresentative_radial_profile]
    rw [Complex.norm_real, Real.norm_eq_abs]
    simpa only [Complex.ofReal_pow] using
      congrArg (fun z : ℝ => (z : ℂ)) (sq_abs (pekarUnitChoquardRadialProfile ‖y‖))
  unfold pekarUnitChoquardPotential
  rw [hden]
  have hz := coulombPotential_radial_zero (fun r => pekarUnitChoquardRadialProfile r ^ 2)
    pekarUnitChoquardRadial_square_memLp_one pekarUnitChoquardRadial_square_memLp_three
  simpa only [Complex.ofReal_re] using congrArg Complex.re hz

/-- The signed r²qq' moment is absolutely integrable and equals −∫r q².
The auxiliary primitive has nonnegative derivative, so no unjustified
absolute integrability is assumed in the improper FTC. -/
lemma pekarUnitChoquard_radial_derivative_moment :
    IntegrableOn (fun r : ℝ => r ^ 2 * pekarUnitChoquardRadialProfile r *
      deriv pekarUnitChoquardRadialProfile r) (Ioi 0) volume ∧
    (∫ r in Ioi (0 : ℝ), r ^ 2 * pekarUnitChoquardRadialProfile r *
      deriv pekarUnitChoquardRadialProfile r) =
      -(∫ r in Ioi (0 : ℝ), r * pekarUnitChoquardRadialProfile r ^ 2) := by
  let q := pekarUnitChoquardRadialProfile
  let J : ℝ → ℝ := fun r => r ^ 2 * q r * deriv q r
  let F : ℝ → ℝ := fun r => r * q r ^ 2
  let I : ℝ := ∫ r in Ioi (0 : ℝ), F r
  let A : ℝ → ℝ := fun r => -(r ^ 2 * q r ^ 2) + 2 * ∫ s in (0 : ℝ)..r, F s
  have hq := pekarUnitChoquardRadialProfile_contDiff
  have hFc : Continuous F := continuous_id.mul (hq.continuous.pow 2)
  have hAd (r : ℝ) : HasDerivAt A (-2 * J r) r := by
    have hqd := ((hq.differentiable (by simp)) r).hasDerivAt
    have hprim : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, F s) (F r) r :=
      intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable _ _)
        hFc.aestronglyMeasurable.stronglyMeasurableAtFilter hFc.continuousAt
    have hd := (((hasDerivAt_id r).pow 2).mul (hqd.pow 2)).neg.add (hprim.const_mul 2)
    convert hd using 1
    · funext t
      simp only [A, q, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    · simp only [F, J, q, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      ring
  have hpos (r : ℝ) (hr : r ∈ Ioi 0) : 0 ≤ -2 * J r := by
    have hn : J r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sq_nonneg r) (pekarUnitChoquardRadialProfile_pos r).le)
      (pekarUnitChoquardRadialProfile_deriv_neg hr).le
    linarith
  have hprimlim : Tendsto (fun r : ℝ => ∫ s in (0 : ℝ)..r, F s) atTop (𝓝 I) :=
    intervalIntegral_tendsto_integral_Ioi 0 pekarUnitChoquard_first_square_integrable tendsto_id
  have hAlim : Tendsto A atTop (𝓝 (2 * I)) := by
    have h := (pekarUnitChoquardRadialProfile_polynomial_sq_tendsto 2).neg.add (hprimlim.const_mul 2)
    simpa only [neg_zero, zero_add] using h
  have hAi := integrableOn_Ioi_deriv_of_nonneg' (fun r hr => hAd r) hpos hAlim
  have hAe := integral_Ioi_of_hasDerivAt_of_nonneg' (fun r hr => hAd r) hpos hAlim
  have hA0 : A 0 = 0 := by simp [A]
  rw [hA0, sub_zero] at hAe
  have hJi : IntegrableOn J (Ioi 0) volume := by
    apply (hAi.const_mul (-1 / 2 : ℝ)).congr
    exact Eventually.of_forall (fun r => by ring)
  have hJe : (∫ r in Ioi (0 : ℝ), J r) = -I := by
    have he := integral_const_mul (-2 : ℝ) J (μ := (volume : Measure ℝ).restrict (Ioi 0))
    rw [he] at hAe
    linarith
  exact ⟨hJi, hJe⟩

/-- The literal source moment σ(R) is V(0), not merely nonzero. -/
theorem pekarUnitDilationRadialProfile_sigma :
    IntegrableOn (fun r : ℝ => r * pekarUnitChoquardRadialProfile r * pekarUnitDilationRadialProfile r)
      (Ioi 0) volume ∧
    radialHomogeneousSigma pekarUnitDilationRadialProfile = (pekarUnitChoquardPotential 0).re := by
  obtain ⟨hJi, hJe⟩ := pekarUnitChoquard_radial_derivative_moment
  have hi := (pekarUnitChoquard_first_square_integrable.const_mul 2).add hJi
  have hfun : (fun r : ℝ => 2 * (r * pekarUnitChoquardRadialProfile r ^ 2) +
      r ^ 2 * pekarUnitChoquardRadialProfile r * deriv pekarUnitChoquardRadialProfile r) =
      (fun r => r * pekarUnitChoquardRadialProfile r * pekarUnitDilationRadialProfile r) := by
    funext r
    unfold pekarUnitDilationRadialProfile
    ring
  refine ⟨?_, ?_⟩
  · exact hi.congr (Eventually.of_forall (congrFun hfun))
  unfold radialHomogeneousSigma
  rw [← hfun, integral_add (pekarUnitChoquard_first_square_integrable.const_mul 2) hJi,
    integral_const_mul, hJe, pekarUnitChoquardPotential_zero_moment]
  ring

end Spatial.Analysis
