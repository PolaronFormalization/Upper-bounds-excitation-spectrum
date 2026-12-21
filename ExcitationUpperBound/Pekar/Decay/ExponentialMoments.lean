import ExcitationUpperBound.Pekar.Decay.ExponentialBaseDecay

/-! Polynomial moments supplied by the electron's eventual exponential
majorant, using the already verified spatial radial integration formula. -/
noncomputable section
open MeasureTheory Filter Set
namespace Spatial.Analysis

lemma integrable_spatial_norm_pow_mul_exp (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Spatial.EuclideanSpace3 =>
      ‖x‖ ^ n * Real.exp (-a * ‖x‖)) volume := by
  have hi : IntegrableOn (fun r : ℝ => r ^ (n + 2) * Real.exp (-a * r))
      (Ioi 0) volume := by
    simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := ((n + 2 : ℕ) : ℝ))
        (p := (1 : ℝ)) (b := a) (by
          have hn : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith) (by norm_num) ha
  refine ⟨(by fun_prop), ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
    (fun x : Spatial.EuclideanSpace3 =>
      mul_nonneg (pow_nonneg (norm_nonneg x) n) (Real.exp_pos _).le))).mpr
  rw [lintegral_radial_spatial
      (fun r : ℝ => ENNReal.ofReal (r ^ n * Real.exp (-a * r)))
      (by fun_prop)]
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun r => r ^ (n + 2) * Real.exp (-a * r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le
  have he : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
      ENNReal.ofReal (r ^ n * Real.exp (-a * r))) =
      ENNReal.ofReal (∫ r in Ioi (0 : ℝ),
        r ^ (n + 2) * Real.exp (-a * r)) := by
    simp_rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    have hp : ∀ r : ℝ, r ^ 2 * (r ^ n * Real.exp (-a * r)) =
        r ^ (n + 2) * Real.exp (-a * r) := by
      intro r
      calc
        r ^ 2 * (r ^ n * Real.exp (-a * r)) =
            r ^ (2 + n) * Real.exp (-a * r) := by rw [pow_add, mul_assoc]
        _ = r ^ (n + 2) * Real.exp (-a * r) := by rw [add_comm 2 n]
    simp_rw [hp]
    exact (ofReal_integral_eq_lintegral_ofReal hi hn).symm
  rw [he]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Every polynomial square moment follows from the exact pointwise
exponential bound; the application supplies the actual minimizer bound. -/
theorem integrable_spatial_norm_pow_sq_of_exp_bound
    (ψ : Spatial.EuclideanSpace3 → ℂ) (hψ : Continuous ψ)
    (n : ℕ) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hb : ∀ x, ‖ψ x‖ ≤ C * Real.exp (-a * ‖x‖)) :
    Integrable (fun x : Spatial.EuclideanSpace3 => ‖x‖ ^ n * ‖ψ x‖ ^ 2)
      volume := by
  have hm := (integrable_spatial_norm_pow_mul_exp n
    (show 0 < 2 * a by positivity)).const_mul (C ^ 2)
  have hs : AEStronglyMeasurable
      (fun x : Spatial.EuclideanSpace3 => ‖x‖ ^ n * ‖ψ x‖ ^ 2)
      (volume : Measure Spatial.EuclideanSpace3) := by
    exact ((continuous_norm.pow n).mul (hψ.norm.pow 2)).aestronglyMeasurable
  apply hm.mono' hs
  filter_upwards [] with x
  have hsq : ‖ψ x‖ ^ 2 ≤ C ^ 2 * Real.exp (-(2 * a) * ‖x‖) := by
    have hp := hb x
    have hnon : 0 ≤ ‖ψ x‖ := norm_nonneg _
    have hR : 0 ≤ C * Real.exp (-a * ‖x‖) := mul_nonneg hC (Real.exp_pos _).le
    have he : Real.exp (-(2 * a) * ‖x‖) =
        (Real.exp (-a * ‖x‖)) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [he]
    nlinarith [sq_nonneg (C * Real.exp (-a * ‖x‖) - ‖ψ x‖)]
  have hpow : 0 ≤ ‖x‖ ^ n := pow_nonneg (norm_nonneg _) _
  change ‖‖x‖ ^ n * ‖ψ x‖ ^ 2‖ ≤
    C ^ 2 * (‖x‖ ^ n * Real.exp (-(2 * a) * ‖x‖))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpow (sq_nonneg _))]
  nlinarith [mul_nonneg hpow (sub_nonneg.mpr hsq)]

/-- Every polynomial square moment of the original positive Pekar
minimizer representative is finite. -/
theorem integrable_pekar_real_minimizer_polynomial_moment
    (f : SobolevRealWeakSpace 1)
    (hmass : ‖f.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex f) =
      pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (f.val (SobolevMultiIndex.zero 1) x).re)
    (n : ℕ) :
    Integrable (fun x : Spatial.EuclideanSpace3 => ‖x‖ ^ n *
      ‖pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex f) x‖ ^ 2)
      volume := by
  let u := SobolevRealWeakSpace.toComplex f
  have hu : ∀ᵐ x ∂volume, (u.val (SobolevMultiIndex.zero 1) x).im = 0 :=
    SobolevRealWeakSpace.coordinate_ae_real f (SobolevMultiIndex.zero 1)
  let a : ℝ := Real.sqrt (-3 * pekarMassEnergy 1) / 2
  have hμ : 0 < Real.sqrt (-3 * pekarMassEnergy 1) :=
    Real.sqrt_pos.mpr pekar_multiplier_mu_pos
  have ha : 0 < a := by dsimp [a]; positivity
  have halt : a < Real.sqrt (-3 * pekarMassEnergy 1) := by
    dsimp [a]
    linarith
  obtain ⟨A, hA, hb⟩ :=
    pekar_real_minimizer_exponential_bound f hmass henergy hpos ha halt
  exact integrable_spatial_norm_pow_sq_of_exp_bound _
    (pekar_real_minimizer_smooth u hmass henergy hu).1.continuous
    n ha hA.le hb

end Spatial.Analysis
