import ExcitationUpperBound.Analysis.Potential.CoulombFourierMoments
import ExcitationUpperBound.Analysis.Sobolev.SobolevFourierNormBounds

/-! Quantitative L¹ moments of the actual Coulomb Fourier symbol. -/
noncomputable section
open MeasureTheory Filter Set Metric
namespace Spatial.Analysis

private lemma integral_reciprocalWeight_weightedFourier_le {m : ℕ}
    (g : SobolevWeakSpace m) :
    (∫ k : Spatial.EuclideanSpace3, inverseQuadraticFourierWeight k *
      ‖sobolevWeightedFourier m (g.val (SobolevMultiIndex.zero m)) k‖) ≤
      Real.pi * ‖sobolevWeightedFourierClass g‖ := by
  let u := g.val (SobolevMultiIndex.zero m)
  have hw := memLp_sobolevWeightedFourier_of_graph g
  have hK : MemLp inverseQuadraticFourierWeight (ENNReal.ofReal (2 : ℝ)) volume := by
    simpa only [ENNReal.ofReal_ofNat] using inverseQuadraticFourierWeight_memLp
  have hW : MemLp (fun k => ‖sobolevWeightedFourier m u k‖)
      (ENNReal.ofReal (2 : ℝ)) volume := by
    simpa only [ENNReal.ofReal_ofNat] using hw.norm
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall inverseQuadraticFourierWeight_nonneg)
    (Eventually.of_forall (fun k => norm_nonneg (sobolevWeightedFourier m u k))) hK hW
  simp only [Real.rpow_two] at hh
  have hKi : (∫ k : Spatial.EuclideanSpace3, inverseQuadraticFourierWeight k ^ 2) = Real.pi ^ 2 := by
    simpa only [inverseQuadraticFourierWeight, inv_pow] using integral_inverseQuadraticWeightSq
  have hWi : (∫ k : Spatial.EuclideanSpace3, ‖sobolevWeightedFourier m u k‖ ^ 2) =
      ‖sobolevWeightedFourierClass g‖ ^ 2 :=
    (sobolevWeightedFourierClass_norm_sq g).symm
  rw [hKi, hWi, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_pos Real.pi_pos,
    abs_of_nonneg (norm_nonneg _)] at hh
  exact hh

/-- A universal order-dependent constant controls all admitted radial moments.
The right side uses the original L¹ representative and original graph norm. -/
theorem exists_coulombFourier_moment_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ), j ≤ m → ∀ (g : SobolevWeakSpace m),
      ∀ h1 : Integrable (g.val (SobolevMultiIndex.zero m)) volume,
      (∫ k : Spatial.EuclideanSpace3, ‖k‖ ^ j * ‖((‖k‖⁻¹) ^ 2 : ℝ) •
        physicalFourierIntegral (g.val (SobolevMultiIndex.zero m)) k‖) ≤
      C * ((∫ x, ‖g.val (SobolevMultiIndex.zero m) x‖) + ‖g‖) := by
  obtain ⟨Cn, hCn, hn⟩ := interior_power_integrable_bound 2 (by norm_num) (by norm_num)
  let A := dilationAmplitude (2 * Real.pi)
  have hA : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  refine ⟨Cn * A + 2 * Real.pi * (2 : ℝ) ^ m, by positivity, ?_⟩
  intro j hj g h1
  let u := g.val (SobolevMultiIndex.zero m)
  let F := physicalFourierIntegral u
  let L := ∫ x, ‖u x‖
  let Q := fun k => inverseQuadraticFourierWeight k * ‖sobolevWeightedFourier m u k‖
  let f := fun k : Spatial.EuclideanSpace3 => ‖k‖ ^ j * ‖((‖k‖⁻¹) ^ 2 : ℝ) • F k‖
  have hi : Integrable f volume := integrable_coulombFourier_norm_moment hj g h1
  have hL : 0 ≤ L := integral_nonneg (fun _ => norm_nonneg _)
  have hF (k : Spatial.EuclideanSpace3) : ‖F k‖ ≤ A * L :=
    physicalFourierIntegral_norm_bound u h1 k
  have hnear : (∫ k : Spatial.EuclideanSpace3 in ball 0 1, f k) ≤ Cn * A * L := by
    have hb : (∫ k : Spatial.EuclideanSpace3 in ball 0 1, f k) ≤
        ∫ k : Spatial.EuclideanSpace3 in ball 0 1, (A * L) * ‖k‖ ^ (-(2 : ℝ)) := by
      apply integral_mono_ae hi.integrableOn (((hn 1 (by norm_num)).1).const_mul (A * L))
      filter_upwards [ae_restrict_mem measurableSet_ball] with k hk
      change ‖k‖ ^ j * ‖((‖k‖⁻¹) ^ 2 : ℝ) • F k‖ ≤ (A * L) * ‖k‖ ^ (-(2 : ℝ))
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      have hp : ‖k‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg k) (mem_ball_zero_iff.mp hk).le
      have he : ‖k‖ ^ (-(2 : ℝ)) = (‖k‖⁻¹) ^ 2 := by norm_num [inv_pow]
      rw [he]
      calc
        _ ≤ 1 * ((‖k‖⁻¹) ^ 2 * ‖F k‖) := mul_le_mul_of_nonneg_right hp (by positivity)
        _ ≤ _ := by simpa only [one_mul, mul_comm] using
          mul_le_mul_of_nonneg_left (hF k) (sq_nonneg (‖k‖⁻¹))
    rw [integral_const_mul] at hb
    have hn1 : (∫ k : Spatial.EuclideanSpace3 in ball 0 1, ‖k‖ ^ (-(2 : ℝ))) ≤ Cn := by
      simpa only [Real.one_rpow, mul_one] using (hn 1 (by norm_num)).2
    nlinarith [mul_le_mul_of_nonneg_left hn1 (mul_nonneg hA hL)]
  have hw := memLp_sobolevWeightedFourier_of_graph g
  have hp : MemLp Q 1 volume := inverseQuadraticFourierWeight_memLp.fun_mul hw.norm
  have hQ : Integrable Q volume := memLp_one_iff_integrable.mp hp
  have hfar : (∫ k : Spatial.EuclideanSpace3 in (ball 0 1)ᶜ, f k) ≤ 2 * Real.pi * ‖sobolevWeightedFourierClass g‖ := by
    have hb : (∫ k : Spatial.EuclideanSpace3 in (ball 0 1)ᶜ, f k) ≤ ∫ k : Spatial.EuclideanSpace3 in (ball 0 1)ᶜ, 2 * Q k := by
      apply integral_mono_ae hi.integrableOn (hQ.const_mul 2).integrableOn
      have hcompat := physicalFourierIntegral_compat u h1 (Lp.memLp u)
      simp only [Lp.toLp_coeFn] at hcompat
      filter_upwards [ae_restrict_mem measurableSet_ball.compl,
        ae_restrict_of_ae hcompat] with k hk hfk
      have hr : 1 ≤ ‖k‖ := le_of_not_gt (fun hh => hk (mem_ball_zero_iff.mpr hh))
      have hq : (‖k‖⁻¹) ^ 2 ≤ 2 * inverseQuadraticFourierWeight k := by
        unfold inverseQuadraticFourierWeight
        rw [inv_pow, inv_eq_one_div, ← div_eq_mul_inv]
        apply (div_le_div_iff₀ (by nlinarith : 0 < ‖k‖ ^ 2)
          (by positivity : 0 < 1 + ‖k‖ ^ 2)).mpr
        nlinarith
      change ‖k‖ ^ j * ‖((‖k‖⁻¹) ^ 2 : ℝ) • F k‖ ≤
        2 * (inverseQuadraticFourierWeight k * ‖sobolevWeightedFourier m u k‖)
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      change F k = physicalFourierUnitary u k at hfk
      rw [hfk, sobolevWeightedFourier, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sobolevPolynomialWeight_nonneg m k)]
      have hprod := mul_le_mul (norm_pow_le_sobolevPolynomialWeight hj k) hq
        (sq_nonneg (‖k‖⁻¹)) (sobolevPolynomialWeight_nonneg m k)
      nlinarith [mul_le_mul_of_nonneg_right hprod (norm_nonneg (physicalFourierUnitary u k))]
    have hs : (∫ k : Spatial.EuclideanSpace3 in (ball 0 1)ᶜ, 2 * Q k) ≤ ∫ k : Spatial.EuclideanSpace3, 2 * Q k :=
      setIntegral_le_integral (hQ.const_mul 2)
        (Eventually.of_forall (fun k => by
          change 0 ≤ 2 * (inverseQuadraticFourierWeight k * ‖sobolevWeightedFourier m u k‖)
          exact mul_nonneg (by norm_num) (mul_nonneg
            (inverseQuadraticFourierWeight_nonneg k) (norm_nonneg _))))
    have hcs := integral_reciprocalWeight_weightedFourier_le g
    simp only [integral_const_mul] at hb hs
    change (∫ k : Spatial.EuclideanSpace3, Q k) ≤
      Real.pi * ‖sobolevWeightedFourierClass g‖ at hcs
    nlinarith
  have hweight : ‖sobolevWeightedFourierClass g‖ ≤ (2 : ℝ) ^ m * ‖g‖ := by
    have hs := weightedFourierClass_norm_sq_le_sobolev g
    have he : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
      simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using (pow_right_comm (2 : ℝ) 2 m)
    rw [he] at hs
    apply (sq_le_sq₀ (norm_nonneg (sobolevWeightedFourierClass g))
      (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m) (norm_nonneg g))).mp
    simpa only [mul_pow] using hs
  have hsplit := integral_add_compl
    (s := ball (0 : Spatial.EuclideanSpace3) (1 : ℝ)) measurableSet_ball hi
  change (∫ k : Spatial.EuclideanSpace3 in ball 0 1, f k) + (∫ k : Spatial.EuclideanSpace3 in (ball 0 1)ᶜ, f k) = ∫ k : Spatial.EuclideanSpace3, f k at hsplit
  change (∫ k : Spatial.EuclideanSpace3, f k) ≤ (Cn * A + 2 * Real.pi * (2 : ℝ) ^ m) * (L + ‖g‖)
  rw [← hsplit]
  nlinarith [mul_nonneg (mul_nonneg hCn hA) (norm_nonneg g),
    mul_nonneg (by positivity : 0 ≤ 2 * Real.pi * (2 : ℝ) ^ m) hL,
    mul_le_mul_of_nonneg_left hweight (by positivity : 0 ≤ 2 * Real.pi)]

end Spatial.Analysis
