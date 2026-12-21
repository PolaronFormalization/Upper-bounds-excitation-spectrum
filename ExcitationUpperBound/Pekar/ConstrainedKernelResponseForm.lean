import ExcitationUpperBound.Pekar.ConstrainedKernelResponse

/-! The actual dilation response in the original real H¹ form, derived
from its proved compact-test PDE, rather than supplied as an assumption. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace Spatial.Analysis

private lemma centeredReal_toComplex :
    SobolevRealWeakSpace.toComplex pekarCenteredRealMinimizer = pekarCenteredMinimizer := rfl

/-- Compact-test weak equations extend to all original H¹ tests by the
already verified core approximation and continuity of the gradient pairing. -/
theorem weakLaplacianEquation_sobolev_gradient_pairing (μ : ℝ)
    (u : SobolevWeakSpace 1) (f : Spatial.OnePhonon)
    (hw : WeakLaplacianEquation μ (u.val (SobolevMultiIndex.zero 1)) f)
    (k : SobolevWeakSpace 1) :
    ⟪sobolevGradientCLM u, sobolevGradientCLM k⟫_ℂ +
      (μ : ℂ) * ⟪u.val (SobolevMultiIndex.zero 1), k.val (SobolevMultiIndex.zero 1)⟫_ℂ =
      ⟪f, k.val (SobolevMultiIndex.zero 1)⟫_ℂ := by
  have hφ (φ : CompactSchwartzTest) :
      ⟪sobolevGradientCLM u, sobolevGradientCLM (compactTestToSobolev 1 φ)⟫_ℂ +
        (μ : ℂ) * ⟪u.val (SobolevMultiIndex.zero 1), CompactSchwartzTest.toLp 2 φ⟫_ℂ =
        ⟪f, CompactSchwartzTest.toLp 2 φ⟫_ℂ := by
    have h := hw φ
    have hsecond (j : Fin 3) : (compactTestToSobolev 2 φ).val (SobolevMultiIndex.pureAxis 2 j) =
        CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j
          (CompactSchwartzTest.coordinateDerivative j φ)) := by
      change CompactSchwartzTest.toLp 2 (sobolevTestDerivative (SobolevMultiIndex.pureAxis 2 j) φ) = _
      rw [sobolevTestDerivative_pureAxis_two]
    rw [sobolevEllipticTestOperator_apply, inner_add_right, inner_neg_right, inner_sum,
      inner_smul_right, compactTestToSobolev_zeroth] at h
    simp_rw [hsecond] at h
    rw [← sobolevGradient_compactTest_inner] at h
    exact h
  obtain ⟨_, _, φ, _, _, _, ht⟩ := exists_sobolevCore_approximation 1 k
  let F : SobolevWeakSpace 1 → ℂ := fun v =>
    ⟪sobolevGradientCLM u, sobolevGradientCLM v⟫_ℂ +
      (μ : ℂ) * ⟪u.val (SobolevMultiIndex.zero 1),
        sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1) v⟫_ℂ -
      ⟪f, sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1) v⟫_ℂ
  have hc : Continuous F := by unfold F; fun_prop
  have hzero (n : ℕ) : F (compactTestToSobolev 1 (φ n)) = 0 := by
    unfold F
    rw [sobolevCoordinateCLM_apply, compactTestToSobolev_zeroth]
    exact sub_eq_zero.mpr (hφ (φ n))
  have hlim := (hc.tendsto k).comp ht
  have hlimzero : Tendsto (fun n => F (compactTestToSobolev 1 (φ n))) atTop (𝓝 0) := by
    simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  have he := tendsto_nhds_unique hlim hlimzero
  change ⟪sobolevGradientCLM u, sobolevGradientCLM k⟫_ℂ +
    (μ : ℂ) * ⟪u.val (SobolevMultiIndex.zero 1), k.val (SobolevMultiIndex.zero 1)⟫_ℂ -
    ⟪f, k.val (SobolevMultiIndex.zero 1)⟫_ℂ = 0 at he
  exact sub_eq_zero.mp he

/-- Chosen actual real H¹ dilation response. -/
def pekarUnitRealDilationResponse : SobolevRealWeakSpace 1 :=
  Classical.choose exists_pekarUnitDilation_real_response

theorem pekarUnitRealDilationResponse_toComplex :
    SobolevRealWeakSpace.toComplex pekarUnitRealDilationResponse = pekarUnitDilationSobolev :=
  Classical.choose_spec exists_pekarUnitDilation_real_response

private lemma dilation_coulomb_source (x : Spatial.EuclideanSpace3) :
    pekarUnitLinearizedCoulomb pekarUnitDilationSobolev x =
      coulombPotential (fun y => pekarUnitChoquardRepresentative y *
        (pekarUnitDilationRealRepresentative y : ℂ)) x := by
  unfold pekarUnitLinearizedCoulomb coulombPotential
  apply integral_congr_ae
  filter_upwards [pekarUnitChoquard_zeroth_ae, pekarUnitDilationSobolev_real_ae] with y hQ hR
  unfold sobolevCrossDensity
  rw [hQ, hR, pekarUnitChoquardRepresentative_radial_profile]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The actual original form response L₊R = −2Q on every real H¹ test. -/
theorem pekarUnitRealDilationResponse_form (k : SobolevRealWeakSpace 1) :
    unitLinearizedRealForm pekarUnitRealDilationResponse k =
      -2 * (⟪pekarUnitChoquard.val (SobolevMultiIndex.zero 1),
        (SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1)⟫_ℂ).re := by
  obtain ⟨f, hf, hw⟩ := exists_pekarUnitDilation_weak_response
  let q := pekarUnitChoquard.val (SobolevMultiIndex.zero 1)
  let r := pekarUnitDilationSobolev.val (SobolevMultiIndex.zero 1)
  have hfeq : f = pekarUnitLinearizedSource pekarUnitDilationSobolev - (2 : ℂ) • q := by
    apply Lp.ext
    filter_upwards [hf, pekarUnitLinearizedSource_ae pekarUnitDilationSobolev,
      pekarUnitDilationSobolev_real_ae, pekarUnitChoquard_zeroth_ae,
      Lp.coeFn_sub (pekarUnitLinearizedSource pekarUnitDilationSobolev) ((2 : ℂ) • q),
      Lp.coeFn_smul (2 : ℂ) q] with x hf hs hr hq hsub hmul
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hmul]
    change f x = pekarUnitLinearizedSource pekarUnitDilationSobolev x - (2 : ℂ) * q x
    change q x = pekarUnitChoquardRepresentative x at hq
    rw [hf, hs, hr, hq, dilation_coulomb_source, pekarUnitDilationRealRepresentative_cast]
    ring
  have hp := weakLaplacianEquation_sobolev_gradient_pairing 1 pekarUnitDilationSobolev f hw
    (SobolevRealWeakSpace.toComplex k)
  rw [hfeq, inner_sub_left, inner_smul_left] at hp
  norm_num only [Complex.ofReal_one, one_mul, map_ofNat] at hp
  have he : unitLinearizedTestPairing pekarUnitDilationSobolev (SobolevRealWeakSpace.toComplex k) =
      (-2 : ℂ) * ⟪q, (SobolevRealWeakSpace.toComplex k).val (SobolevMultiIndex.zero 1)⟫_ℂ := by
    unfold unitLinearizedTestPairing
    linear_combination hp
    all_goals with_unfolding_all rfl
  unfold unitLinearizedRealForm
  rw [pekarUnitRealDilationResponse_toComplex, he]
  norm_num [Complex.mul_re]
  all_goals with_unfolding_all rfl

/-- The physical H¹ test obtained by undoing the exact normalization of R. -/
def pekarPhysicalDilationResponse : SobolevRealWeakSpace 1 :=
  pekarUnitLinearizedTransportInverse pekarUnitRealDilationResponse

lemma pekarPhysicalDilationResponse_transport :
    pekarUnitLinearizedTransport pekarPhysicalDilationResponse = pekarUnitRealDilationResponse :=
  pekarUnitLinearizedTransport_right_inverse _

/-- The exact nonzero pairing needed to rule out a projection-created null
vector, in the physical mass-one convention. -/
theorem pekarPhysicalDilationResponse_mass_pairing :
    (⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
      (SobolevRealWeakSpace.toComplex pekarPhysicalDilationResponse).val
        (SobolevMultiIndex.zero 1)⟫_ℂ).re = 1/2 := by
  have hm := pekarUnitLinearizedTransport_mass_pairing pekarCenteredRealMinimizer
    pekarPhysicalDilationResponse
  rw [pekarUnitLinearizedTransport_reference, pekarPhysicalDilationResponse_transport,
    pekarUnitRealDilationResponse_toComplex, pekarUnitDilation_mass_pairing] at hm
  have hq := pekarUnitLinearizedTransport_mass_pairing pekarCenteredRealMinimizer
    pekarCenteredRealMinimizer
  rw [pekarUnitLinearizedTransport_reference] at hq
  rw [centeredReal_toComplex] at hm hq
  have hψ := norm_sq_eq_re_inner (𝕜 := ℂ)
    (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))
  change ‖pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)‖ ^ 2 =
    (⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
      pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)⟫_ℂ).re at hψ
  rw [pekarCenteredMinimizer_mass] at hψ
  have hQ := norm_sq_eq_re_inner (𝕜 := ℂ)
    (pekarUnitChoquard.val (SobolevMultiIndex.zero 1))
  change ‖pekarUnitChoquard.val (SobolevMultiIndex.zero 1)‖ ^ 2 =
    (⟪pekarUnitChoquard.val (SobolevMultiIndex.zero 1),
      pekarUnitChoquard.val (SobolevMultiIndex.zero 1)⟫_ℂ).re at hQ
  apply mul_left_cancel₀ (pow_ne_zero 2 pekarUnitLinearizedTransportFactor_pos.ne')
  nlinarith

/-- The original real form satisfies L₊η = 2λψ, λ=3eᴾᵉᵏ. -/
theorem pekarPhysicalDilationResponse_form (g : SobolevRealWeakSpace 1) :
    pekarPhysicalLinearizedRealForm pekarPhysicalDilationResponse g =
      (2 * (3 * pekarMassEnergy 1)) *
        (⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
          (SobolevRealWeakSpace.toComplex g).val (SobolevMultiIndex.zero 1)⟫_ℂ).re := by
  have hm := pekarUnitLinearizedTransport_mass_pairing pekarCenteredRealMinimizer g
  rw [pekarUnitLinearizedTransport_reference, centeredReal_toComplex] at hm
  have hu := pekarUnitRealDilationResponse_form (pekarUnitLinearizedTransport g)
  rw [hm] at hu
  have ht := pekarUnitLinearizedRealForm_scaling pekarPhysicalDilationResponse g
  rw [pekarPhysicalDilationResponse_transport, hu] at ht
  have hcoef : pekarUnitLinearizedFormScale * (-3 * pekarMassEnergy 1) =
      pekarUnitLinearizedTransportFactor ^ 2 := by
    unfold pekarUnitLinearizedFormScale
    rw [← pekarUnitChoquardScale_sq]
    field_simp [pekarUnitChoquardScale_pos.ne']
  have hcoef' : pekarUnitLinearizedFormScale * (2 * (3 * pekarMassEnergy 1)) =
      -2 * pekarUnitLinearizedTransportFactor ^ 2 := by nlinarith
  apply mul_left_cancel₀ pekarUnitLinearizedFormScale_pos.ne'
  calc
    _ = -2 * pekarUnitLinearizedTransportFactor ^ 2 *
      (⟪pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1),
        (SobolevRealWeakSpace.toComplex g).val (SobolevMultiIndex.zero 1)⟫_ℂ).re := by
        nlinarith [ht]
    _ = _ := by rw [← hcoef']; ring

end Spatial.Analysis
