import ExcitationUpperBound.Analysis.Potential.CoulombFourierIntegrability
import ExcitationUpperBound.Analysis.Sobolev.SobolevDerivativeRepresentatives

/-! Frequency moments of the Coulomb inverse integral. The limiting multiplier
is used in L¹ only; no L² membership of the Coulomb potential is assumed. -/
noncomputable section
open MeasureTheory Filter Set Metric
namespace Spatial.Analysis

/-- The ordinary Fourier integral of the zeroth coordinate agrees with its
original unitary image, without replacing the original L² class. -/
private lemma coulomb_fourier_zeroth_ae {m : ℕ} (g : SobolevWeakSpace m)
    (h1 : Integrable (g.val (SobolevMultiIndex.zero m)) volume) :
    physicalFourierIntegral (g.val (SobolevMultiIndex.zero m)) =ᵐ[volume]
      physicalFourierUnitary (g.val (SobolevMultiIndex.zero m)) := by
  have h := physicalFourierIntegral_compat _ h1
    (Lp.memLp (g.val (SobolevMultiIndex.zero m)))
  simpa only [Lp.toLp_coeFn] using h

/-- Every radial moment through the admitted Sobolev order is integrable
against the actual singular Fourier symbol. -/
theorem integrable_coulombFourier_norm_moment {m j : ℕ} (hj : j ≤ m)
    (g : SobolevWeakSpace m)
    (h1 : Integrable (g.val (SobolevMultiIndex.zero m)) volume) :
    Integrable (fun k => ‖k‖ ^ j * ‖((‖k‖⁻¹) ^ 2 : ℝ) •
      physicalFourierIntegral (g.val (SobolevMultiIndex.zero m)) k‖) volume := by
  let u := g.val (SobolevMultiIndex.zero m)
  let F := physicalFourierIntegral u
  let C := dilationAmplitude (2 * Real.pi) * ∫ x, ‖u x‖
  have hF (k : Spatial.EuclideanSpace3) : ‖F k‖ ≤ C :=
    physicalFourierIntegral_norm_bound u h1 k
  have hK : Measurable (fun k : Spatial.EuclideanSpace3 => (‖k‖⁻¹) ^ (2 : ℕ)) :=
    measurable_norm.fun_inv.pow_const 2
  have hmeas : AEStronglyMeasurable
      (fun k : Spatial.EuclideanSpace3 => ‖k‖ ^ j * ‖((‖k‖⁻¹) ^ 2 : ℝ) • F k‖)
      (volume : Measure Spatial.EuclideanSpace3) := by
    apply Measurable.aestronglyMeasurable
    have hmf : Measurable F := (physicalFourierIntegral_continuous u h1).measurable
    have hms : Measurable (fun k : Spatial.EuclideanSpace3 =>
        ((‖k‖⁻¹) ^ 2 : ℝ) • F k) := by
      simpa only [Pi.smul_def'] using hK.smul hmf
    simpa only [Pi.mul_def] using (measurable_norm.pow_const j).mul hms.norm
  obtain ⟨Cn, hCn, hn⟩ := interior_power_integrable_bound 2 (by norm_num) (by norm_num)
  have hnear : IntegrableOn
      (fun k : Spatial.EuclideanSpace3 => ‖k‖ ^ j * ‖((‖k‖⁻¹) ^ 2 : ℝ) • F k‖)
      (ball 0 1) volume := by
    apply (((hn 1 (by norm_num)).1).const_mul C).mono' hmeas.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball] with k hk
    change ‖‖k‖ ^ j * ‖((‖k‖⁻¹) ^ 2 : ℝ) • F k‖‖ ≤ C * ‖k‖ ^ (-(2 : ℝ))
    rw [Real.norm_of_nonneg (by positivity), norm_smul,
      Real.norm_of_nonneg (sq_nonneg _)]
    have hp : ‖k‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg k)
      (mem_ball_zero_iff.mp hk).le
    have he : ‖k‖ ^ (-(2 : ℝ)) = (‖k‖⁻¹) ^ 2 := by norm_num [inv_pow]
    rw [he]
    calc
      _ ≤ 1 * ((‖k‖⁻¹) ^ 2 * ‖F k‖) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
      _ ≤ C * (‖k‖⁻¹) ^ 2 := by
        simpa only [one_mul, mul_comm] using
          mul_le_mul_of_nonneg_left (hF k) (sq_nonneg (‖k‖⁻¹))
  have hw : MemLp (sobolevWeightedFourier m u) 2 volume :=
    (exists_sobolevWeakSpace_iff_weightedFourier m u).mp ⟨g, rfl⟩
  have hp : MemLp (fun k => inverseQuadraticFourierWeight k *
      ‖sobolevWeightedFourier m u k‖) 1 volume :=
    inverseQuadraticFourierWeight_memLp.fun_mul hw.norm
  have hmajor := (memLp_one_iff_integrable.mp hp).const_mul 2
  have hfar : IntegrableOn
      (fun k : Spatial.EuclideanSpace3 => ‖k‖ ^ j * ‖((‖k‖⁻¹) ^ 2 : ℝ) • F k‖)
      (ball 0 1)ᶜ volume := by
    apply hmajor.integrableOn.mono' hmeas.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball.compl,
      ae_restrict_of_ae (coulomb_fourier_zeroth_ae g h1)] with k hk hfk
    have hr : 1 ≤ ‖k‖ := le_of_not_gt (fun hh => hk (mem_ball_zero_iff.mpr hh))
    have hq : (‖k‖⁻¹) ^ 2 ≤ 2 * inverseQuadraticFourierWeight k := by
      unfold inverseQuadraticFourierWeight
      rw [inv_pow, inv_eq_one_div, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ (by nlinarith : 0 < ‖k‖ ^ 2)
        (by positivity : 0 < 1 + ‖k‖ ^ 2)).mpr
      nlinarith
    change ‖‖k‖ ^ j * ‖((‖k‖⁻¹) ^ 2 : ℝ) • F k‖‖ ≤
      2 * (inverseQuadraticFourierWeight k * ‖sobolevWeightedFourier m u k‖)
    rw [Real.norm_of_nonneg (by positivity), norm_smul,
      Real.norm_of_nonneg (sq_nonneg _)]
    change F k = physicalFourierUnitary u k at hfk
    rw [hfk]
    have hwNorm : ‖sobolevWeightedFourier m u k‖ =
        sobolevPolynomialWeight m k * ‖physicalFourierUnitary u k‖ := by
      rw [sobolevWeightedFourier, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sobolevPolynomialWeight_nonneg _ _)]
    rw [hwNorm]
    have hprod := mul_le_mul (norm_pow_le_sobolevPolynomialWeight hj k) hq
      (sq_nonneg (‖k‖⁻¹)) (sobolevPolynomialWeight_nonneg m k)
    nlinarith [mul_le_mul_of_nonneg_right hprod
      (norm_nonneg (physicalFourierUnitary u k))]
  simpa only [union_compl_self, integrableOn_univ] using hnear.union hfar

/-- Admitted physical derivative monomials also have integrable singular symbols. -/
theorem integrable_coulombFourier_monomial {m : ℕ} (g : SobolevWeakSpace m)
    (h1 : Integrable (g.val (SobolevMultiIndex.zero m)) volume)
    (β : SobolevMultiIndex m) :
    Integrable (fun k => sobolevFourierMonomial β k *
      (((‖k‖⁻¹) ^ 2 : ℝ) • physicalFourierIntegral
        (g.val (SobolevMultiIndex.zero m)) k)) volume := by
  have hb (k : Spatial.EuclideanSpace3) :
      ‖sobolevFourierMonomial β k‖ ≤ ‖k‖ ^ β.degree := by
    simp only [sobolevFourierMonomial, norm_prod, norm_pow, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real]
    calc
      _ ≤ ∏ i : Fin 3, ‖k‖ ^ β.val i :=
        Finset.prod_le_prod₀ (fun i _ => by positivity)
          (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le k i) _)
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum]; rfl
  have hi := integrable_inverse_sq_physicalFourierIntegral _ h1
    (Lp.memLp (g.val (SobolevMultiIndex.zero m)))
  apply (integrable_coulombFourier_norm_moment β.property g h1).mono'
    ((continuous_sobolevFourierMonomial β).aestronglyMeasurable.mul hi.aestronglyMeasurable)
  exact Eventually.of_forall (fun k => by
    change ‖sobolevFourierMonomial β k *
      (((‖k‖⁻¹) ^ 2 : ℝ) • physicalFourierIntegral
        (g.val (SobolevMultiIndex.zero m)) k)‖ ≤
      ‖k‖ ^ β.degree * ‖((‖k‖⁻¹) ^ 2 : ℝ) • physicalFourierIntegral
        (g.val (SobolevMultiIndex.zero m)) k‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _))

end Spatial.Analysis
