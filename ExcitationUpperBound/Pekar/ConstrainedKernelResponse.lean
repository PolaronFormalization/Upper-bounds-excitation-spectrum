import ExcitationUpperBound.Pekar.Translations.TranslationKernel
import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelDilationWeak
import ExcitationUpperBound.Pekar.TangentChartRealParts
import ExcitationUpperBound.Analysis.Sobolev.SobolevWeightIntegral

/-! The dilation response required to exclude a spurious constrained null
vector. Its real H¹ carrier and mass pairing are derived from the actual R. -/
noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace ContDiff Interval Topology
namespace Spatial.Analysis

/-- The mass-weighted q² moment is inherited from the original L² profile. -/
lemma pekarUnitChoquard_radial_mass_integrable :
    IntegrableOn (fun r : ℝ => r ^ 2 * pekarUnitChoquardRadialProfile r ^ 2) (Ioi 0) volume :=
  newton_radial_square_integrable (pekarUnitChoquardRadialProfile_continuous.pow 2).measurable
    (fun r hr => sq_nonneg _) pekarUnitChoquardRadial_square_memLp_one

/-- Exact signed r³ q q' mass moment, including absolute integrability and
both boundary terms. This is the specialized mass identity needed by η. -/
theorem pekarUnitChoquard_radial_mass_derivative_moment :
    IntegrableOn (fun r : ℝ => r ^ 3 * pekarUnitChoquardRadialProfile r *
      deriv pekarUnitChoquardRadialProfile r) (Ioi 0) volume ∧
    (∫ r in Ioi (0 : ℝ), r ^ 3 * pekarUnitChoquardRadialProfile r *
      deriv pekarUnitChoquardRadialProfile r) =
      -(3/2 : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ 2 * pekarUnitChoquardRadialProfile r ^ 2 := by
  let q := pekarUnitChoquardRadialProfile
  let J : ℝ → ℝ := fun r => r ^ 3 * q r * deriv q r
  let F : ℝ → ℝ := fun r => r ^ 2 * q r ^ 2
  let I : ℝ := ∫ r in Ioi (0 : ℝ), F r
  let A : ℝ → ℝ := fun r => -(r ^ 3 * q r ^ 2) + 3 * ∫ s in (0 : ℝ)..r, F s
  have hq := pekarUnitChoquardRadialProfile_contDiff
  have hFc : Continuous F := (continuous_id.pow 2).mul (hq.continuous.pow 2)
  have hAd (r : ℝ) : HasDerivAt A (-2 * J r) r := by
    have hqd := ((hq.differentiable (by simp)) r).hasDerivAt
    have hprim : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, F s) (F r) r :=
      intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable _ _)
        hFc.aestronglyMeasurable.stronglyMeasurableAtFilter hFc.continuousAt
    have hd := (((hasDerivAt_id r).pow 3).mul (hqd.pow 2)).neg.add (hprim.const_mul 3)
    convert hd using 1
    · funext t
      simp only [A, q, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    · simp only [F, J, q, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      ring
  have hpos (r : ℝ) (hr : r ∈ Ioi 0) : 0 ≤ -2 * J r := by
    have hn : J r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (pow_nonneg hr.le 3) (pekarUnitChoquardRadialProfile_pos r).le)
      (pekarUnitChoquardRadialProfile_deriv_neg hr).le
    linarith
  have hprimlim : Tendsto (fun r : ℝ => ∫ s in (0 : ℝ)..r, F s) atTop (𝓝 I) :=
    intervalIntegral_tendsto_integral_Ioi 0 pekarUnitChoquard_radial_mass_integrable tendsto_id
  have hAlim : Tendsto A atTop (𝓝 (3 * I)) := by
    have h := (pekarUnitChoquardRadialProfile_polynomial_sq_tendsto 3).neg.add (hprimlim.const_mul 3)
    simpa only [neg_zero, zero_add] using h
  have hAi := integrableOn_Ioi_deriv_of_nonneg' (fun r hr => hAd r) hpos hAlim
  have hAe := integral_Ioi_of_hasDerivAt_of_nonneg' (fun r hr => hAd r) hpos hAlim
  have hA0 : A 0 = 0 := by simp [A]
  rw [hA0, sub_zero] at hAe
  have hJi : IntegrableOn J (Ioi 0) volume := by
    apply (hAi.const_mul (-1 / 2 : ℝ)).congr
    exact Eventually.of_forall (fun r => by ring)
  have hJe : (∫ r in Ioi (0 : ℝ), J r) = -(3/2 : ℝ) * I := by
    have he := integral_const_mul (-2 : ℝ) J (μ := (volume : Measure ℝ).restrict (Ioi 0))
    rw [he] at hAe
    linarith
  exact ⟨hJi, hJe⟩

/-- A real H¹ response is obtained by the existing real-part construction;
zeroth-coordinate injectivity proves that it is the original R. -/
theorem exists_pekarUnitDilation_real_response :
    ∃ R : SobolevRealWeakSpace 1, SobolevRealWeakSpace.toComplex R = pekarUnitDilationSobolev := by
  obtain ⟨R, hR⟩ := exists_pekarTangentChart_real_part pekarUnitDilationSobolev
  refine ⟨R, ?_⟩
  apply sobolevWeakSpace_zeroth_injective 1
  apply Lp.ext
  filter_upwards [hR (SobolevMultiIndex.zero 1), pekarUnitDilationSobolev_real_ae]
    with x hx hr
  change R.val (SobolevMultiIndex.zero 1) x = pekarUnitDilationSobolev.val (SobolevMultiIndex.zero 1) x
  rw [hx, hr]
  simp

/-- The unnormalized response has exactly half the mass pairing with Q. -/
theorem pekarUnitDilation_mass_pairing :
    (⟪pekarUnitChoquard.val (SobolevMultiIndex.zero 1),
      pekarUnitDilationSobolev.val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
      (1/2 : ℝ) * ‖pekarUnitChoquard.val (SobolevMultiIndex.zero 1)‖ ^ 2 := by
  let u := pekarUnitChoquard.val (SobolevMultiIndex.zero 1)
  let v := pekarUnitDilationSobolev.val (SobolevMultiIndex.zero 1)
  let q := pekarUnitChoquardRadialProfile
  let R := pekarUnitDilationRadialProfile
  have hi := L2.integrable_inner (𝕜 := ℂ) u v
  have hq := L2.integrable_inner (𝕜 := ℂ) u u
  have hp : (fun x => (⟪u x, v x⟫_ℂ).re) =ᵐ[volume] (fun x => q ‖x‖ * R ‖x‖) := by
    filter_upwards [pekarUnitChoquard_zeroth_ae, pekarUnitDilationSobolev_real_ae] with x hu hv
    change u x = pekarUnitChoquardRepresentative x at hu
    change v x = (pekarUnitDilationRealRepresentative x : ℂ) at hv
    rw [hu, hv, pekarUnitChoquardRepresentative_radial_profile,
      pekarUnitDilationRealRepresentative_radial, RCLike.inner_apply', Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hs : (fun x => (⟪u x, u x⟫_ℂ).re) =ᵐ[volume] (fun x => q ‖x‖ ^ 2) := by
    filter_upwards [pekarUnitChoquard_zeroth_ae] with x hu
    change u x = pekarUnitChoquardRepresentative x at hu
    rw [hu, pekarUnitChoquardRepresentative_radial_profile,
      RCLike.inner_apply', Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hri : (⟪u, v⟫_ℂ).re = ∫ x, (⟪u x, v x⟫_ℂ).re := by
    rw [L2.inner_def]
    exact (integral_re hi).symm
  have hrq : (⟪u, u⟫_ℂ).re = ∫ x, (⟪u x, u x⟫_ℂ).re := by
    rw [L2.inner_def]
    exact (integral_re hq).symm
  have hrp := integral_radial_spatial_real (fun r => q r * R r) (hi.re.congr hp)
  have hrs := integral_radial_spatial_real (fun r => q r ^ 2) (hq.re.congr hs)
  rw [integral_congr_ae hp, hrp] at hri
  rw [integral_congr_ae hs, hrs] at hrq
  obtain ⟨hJi, hJe⟩ := pekarUnitChoquard_radial_mass_derivative_moment
  have hf : (fun r : ℝ => r ^ 2 * (q r * R r)) =
      (fun r => 2 * (r ^ 2 * q r ^ 2) + r ^ 3 * q r * deriv q r) := by
    funext r
    dsimp only [q, R, pekarUnitDilationRadialProfile]
    ring
  rw [hf, integral_add (pekarUnitChoquard_radial_mass_integrable.const_mul 2) hJi,
    integral_const_mul, hJe] at hri
  have hn := norm_sq_eq_re_inner (𝕜 := ℂ) u
  change ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re at hn
  change (⟪u, v⟫_ℂ).re = (1/2 : ℝ) * ‖u‖ ^ 2
  nlinarith

end Spatial.Analysis
