import ExcitationUpperBound.Pekar.Hessian.HessianKernelL2
import ExcitationUpperBound.Analysis.Sobolev.SobolevFourierWeightedNorms

/-!
# Quantitative momentum bounds for the actual response kernel

The elementary inequality relating the three momenta p, q and p-q
separates the kernel into the H¹ Fourier density of the electron and a
radial momentum factor. This gives the ultraviolet and momentum-weighted
estimates without introducing vector-valued Fourier columns.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3
local notation "μ₂" => Measure.prod (volume : Measure Spatial.EuclideanSpace3)
  (volume : Measure Spatial.EuclideanSpace3)

/-- The H¹ Fourier density of the actual electron class. -/
def electronFourierSobolevDensity (ψ : Spatial.OnePhonon) (k : E) : ℝ :=
  (1 + ‖k‖ ^ 2) * ‖physicalFourierUnitary (H := ℂ) ψ k‖ ^ 2

theorem electronFourierSobolevDensity_nonneg (ψ : Spatial.OnePhonon) (k : E) :
    0 ≤ electronFourierSobolevDensity ψ k := by
  unfold electronFourierSobolevDensity
  positivity

theorem electronFourierSobolevDensity_measurable (ψ : Spatial.OnePhonon) :
    Measurable (electronFourierSobolevDensity ψ) := by
  unfold electronFourierSobolevDensity
  exact (measurable_const.add (measurable_norm.pow_const 2)).mul
    ((Lp.stronglyMeasurable (physicalFourierUnitary (H := ℂ) ψ)).measurable.norm.pow_const 2)

theorem electronFourierSobolevDensity_integrable (u : SobolevWeakSpace 1) :
    Integrable (electronFourierSobolevDensity (u.val (SobolevMultiIndex.zero 1))) volume := by
  have h := (exists_sobolevWeakSpace_iff_weightedFourier 1
    (u.val (SobolevMultiIndex.zero 1))).mp ⟨u, rfl⟩
  have hsq := h.integrable_norm_pow (p := 2) (by norm_num)
  apply hsq.congr
  apply Eventually.of_forall
  intro k
  change ‖sobolevWeightedFourier 1 (u.val (SobolevMultiIndex.zero 1)) k‖ ^ 2 = _
  rw [sobolevWeightedFourier_norm_sq]
  simp only [pow_one, electronFourierSobolevDensity]

/-- A pointwise comparison of the three physical momenta. -/
theorem quadraticMomentumWeight_le (p q : E) :
    1 + ‖q‖ ^ 2 ≤ 2 * (1 + ‖p‖ ^ 2) * (1 + ‖p - q‖ ^ 2) := by
  have ht : ‖q‖ ≤ ‖p‖ + ‖p - q‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le p (p - q)
  have hs : ‖q‖ ^ 2 ≤ (‖p‖ + ‖p - q‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 ht
  nlinarith [sq_nonneg (‖p‖ - ‖p - q‖),
    mul_nonneg (sq_nonneg ‖p‖) (sq_nonneg ‖p - q‖)]

/-- The exact scalar kernel has a separated H¹ majorant. -/
theorem hessianMomentumKernel_norm_sq_le_sobolev (ψ : Spatial.OnePhonon) (p q : E) :
    ‖hessianMomentumKernel ψ (p, q)‖ ^ 2 ≤
      2 * dilationAmplitude (2 * Real.pi) ^ 2 *
        electronFourierSobolevDensity ψ (p - q) /
          (‖q‖ ^ 2 * (1 + ‖q‖ ^ 2)) := by
  rw [hessianMomentumKernel_norm_sq]
  by_cases hq : ‖q‖ = 0
  · simp [hq]
  have hq2 : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq))
  have hp : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have hq1 : 0 < 1 + ‖q‖ ^ 2 := by positivity
  have hw : 1 / (1 + ‖p‖ ^ 2) ≤
      2 * (1 + ‖p - q‖ ^ 2) / (1 + ‖q‖ ^ 2) := by
    exact (div_le_div_iff₀ hp hq1).2 (by nlinarith [quadraticMomentumWeight_le p q])
  have hm := mul_le_mul_of_nonneg_left hw
    (show 0 ≤ dilationAmplitude (2 * Real.pi) ^ 2 *
      ‖physicalFourierUnitary (H := ℂ) ψ (p - q)‖ ^ 2 / ‖q‖ ^ 2 by positivity)
  dsimp only [electronFourierSobolevDensity]
  convert hm using 1 <;> field_simp

/-- Products in the difference and input momenta integrate separately. -/
theorem integrable_momentumDifference_product (f g : E → ℝ)
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun z : E × E => f (z.1 - z.2) * g z.2) μ₂ := by
  have h := (productShear_preserving (volume : Measure E) (fun q : E => -q)
    measurable_neg).integrable_comp_of_integrable (hf.mul_prod hg)
  simpa only [Function.comp_def, productShear_apply, sub_eq_add_neg] using h

theorem integral_momentumDifference_product (f g : E → ℝ) :
    (∫ z : E × E, f (z.1 - z.2) * g z.2 ∂μ₂) =
      (∫ k : E, f k) * (∫ q : E, g q) := by
  have h := (productShear_preserving (volume : Measure E) (fun q : E => -q)
    measurable_neg).integral_comp' (fun z : E × E => f z.1 * g z.2)
  simpa only [productShear_apply, sub_eq_add_neg, integral_prod_mul] using h

/-- Any explicit radial majorant gives an actual L² kernel and norm bound. -/
theorem responseKernel_integrable_sq_of_radial_bound
    (ψ : Spatial.OnePhonon)
    (hψ : Integrable (electronFourierSobolevDensity ψ) volume)
    (K : E × E → ℂ) (hK : StronglyMeasurable K)
    (g : E → ℝ) (hg : Integrable g volume)
    (hb : ∀ p q, ‖K (p, q)‖ ^ 2 ≤
      2 * dilationAmplitude (2 * Real.pi) ^ 2 *
        electronFourierSobolevDensity ψ (p - q) * g q) :
    Integrable (fun z => ‖K z‖ ^ 2) μ₂ ∧
      (∫ z : E × E, ‖K z‖ ^ 2 ∂μ₂) ≤
        2 * dilationAmplitude (2 * Real.pi) ^ 2 *
          (∫ k : E, electronFourierSobolevDensity ψ k) * (∫ q : E, g q) := by
  let C : ℝ := 2 * dilationAmplitude (2 * Real.pi) ^ 2
  have hmajor : Integrable
      (fun z : E × E => C * (electronFourierSobolevDensity ψ (z.1 - z.2) * g z.2)) μ₂ :=
    (integrable_momentumDifference_product _ _ hψ hg).const_mul C
  have hi : Integrable (fun z => ‖K z‖ ^ 2) μ₂ := by
    refine hmajor.mono' (hK.norm.pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [C, mul_assoc] using hb z.1 z.2)
  refine ⟨hi, ?_⟩
  have hle := integral_mono_ae hi hmajor (Eventually.of_forall (fun z => by
    simpa only [C, mul_assoc] using hb z.1 z.2))
  rw [integral_const_mul, integral_momentumDifference_product] at hle
  simpa only [C, mul_assoc] using hle

/-- The actual response kernel restricted to input frequencies above L. -/
def responseUltravioletKernel (ψ : Spatial.OnePhonon) (L : ℝ) : E × E → ℂ :=
  {z : E × E | L < ‖z.2‖}.indicator (hessianMomentumKernel ψ)

/-- The actual response kernel multiplied by the input momentum modulus,
with the sharp input cutoff at L. -/
def responseMomentumCutoffKernel (ψ : Spatial.OnePhonon) (L : ℝ) : E × E → ℂ :=
  {z : E × E | ‖z.2‖ ≤ L}.indicator
    (fun z => (‖z.2‖ : ℂ) * hessianMomentumKernel ψ z)

theorem responseUltravioletKernel_stronglyMeasurable (ψ : Spatial.OnePhonon) (L : ℝ) :
    StronglyMeasurable (responseUltravioletKernel ψ L) :=
  (hessianMomentumKernel_stronglyMeasurable ψ).indicator
    (measurableSet_lt measurable_const (measurable_snd.norm))

theorem responseMomentumCutoffKernel_stronglyMeasurable
    (ψ : Spatial.OnePhonon) (L : ℝ) :
    StronglyMeasurable (responseMomentumCutoffKernel ψ L) :=
  ((Complex.continuous_ofReal.comp continuous_snd.norm).stronglyMeasurable.mul
    (hessianMomentumKernel_stronglyMeasurable ψ)).indicator
      (measurableSet_le (measurable_snd.norm) measurable_const)

theorem responseUltravioletKernel_norm_sq_le (ψ : Spatial.OnePhonon) (L : ℝ)
    (p q : E) :
    ‖responseUltravioletKernel ψ L (p, q)‖ ^ 2 ≤
      2 * dilationAmplitude (2 * Real.pi) ^ 2 *
        electronFourierSobolevDensity ψ (p - q) *
          {k : E | L < ‖k‖}.indicator (fun k => (‖k‖ ^ 4)⁻¹) q := by
  by_cases ht : L < ‖q‖
  · simp only [responseUltravioletKernel, Set.indicator_apply, Set.mem_ofPred_eq,
      ht, ite_true]
    have h := hessianMomentumKernel_norm_sq_le_sobolev ψ p q
    by_cases hq : ‖q‖ = 0
    · simpa only [hq, zero_pow (by norm_num : 4 ≠ 0),
        zero_pow (by norm_num : 2 ≠ 0), zero_mul, div_zero, inv_zero, mul_zero] using h
    have hqpos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq)
    apply h.trans
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (by positivity) (electronFourierSobolevDensity_nonneg ψ (p - q)))
      (by positivity) (by nlinarith [sq_nonneg ‖q‖])
  · simp [responseUltravioletKernel, ht]

theorem responseMomentumCutoffKernel_norm_sq_le (ψ : Spatial.OnePhonon) (L : ℝ)
    (p q : E) :
    ‖responseMomentumCutoffKernel ψ L (p, q)‖ ^ 2 ≤
      2 * dilationAmplitude (2 * Real.pi) ^ 2 *
        electronFourierSobolevDensity ψ (p - q) *
          {k : E | ‖k‖ ≤ L}.indicator (fun k => (‖k‖ ^ 2)⁻¹) q := by
  by_cases ht : ‖q‖ ≤ L
  · simp only [responseMomentumCutoffKernel, Set.indicator_apply, Set.mem_ofPred_eq,
      ht, ite_true, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_norm, mul_pow]
    by_cases hq : ‖q‖ = 0
    · simp [hq]
    have hqpos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq)
    have h := mul_le_mul_of_nonneg_left
      (hessianMomentumKernel_norm_sq_le_sobolev ψ p q) (sq_nonneg ‖q‖)
    have hc : ‖q‖ ^ 2 * (2 * dilationAmplitude (2 * Real.pi) ^ 2 *
        electronFourierSobolevDensity ψ (p - q) /
          (‖q‖ ^ 2 * (1 + ‖q‖ ^ 2))) =
        (2 * dilationAmplitude (2 * Real.pi) ^ 2 *
          electronFourierSobolevDensity ψ (p - q)) / (1 + ‖q‖ ^ 2) := by
      field_simp
    rw [hc] at h
    apply h.trans
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (by positivity) (electronFourierSobolevDensity_nonneg ψ (p - q)))
      (by positivity) (by linarith)
  · simp [responseMomentumCutoffKernel, ht]

/-- The inverse-fourth ultraviolet majorant has the exact required scale. -/
theorem exists_inverseFourthTail_integral_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      Integrable ({q : E | L < ‖q‖}.indicator (fun q => (‖q‖ ^ 4)⁻¹)) volume ∧
      (∫ q : E, {k : E | L < ‖k‖}.indicator (fun k => (‖k‖ ^ 4)⁻¹) q) ≤ C / L := by
  obtain ⟨C, hC, h⟩ := exterior_power_integrable_bound 4 (by norm_num)
  refine ⟨C, hC, fun L hL => ?_⟩
  have he : (fun q : E => ‖q‖ ^ (-(4 : ℝ))) = (fun q => (‖q‖ ^ 4)⁻¹) := by
    funext q
    norm_num [Real.rpow_neg, Real.rpow_natCast]
  have hi := (h L hL).1
  have hb := (h L hL).2
  rw [he] at hi hb
  have hs : MeasurableSet {q : E | L < ‖q‖} :=
    measurableSet_lt measurable_const measurable_norm
  refine ⟨(integrable_indicator_iff hs).mpr hi, ?_⟩
  rw [integral_indicator hs]
  convert hb using 1
  norm_num [Real.rpow_neg_one, div_eq_mul_inv]

/-- The inverse-square low-frequency majorant grows at most linearly. -/
theorem exists_inverseSquareCutoff_integral_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      Integrable ({q : E | ‖q‖ ≤ L}.indicator (fun q => (‖q‖ ^ 2)⁻¹)) volume ∧
      (∫ q : E, {k : E | ‖k‖ ≤ L}.indicator (fun k => (‖k‖ ^ 2)⁻¹) q) ≤ C * L := by
  obtain ⟨C, hC, h⟩ := interior_power_integrable_bound 2 (by norm_num) (by norm_num)
  refine ⟨2 * C, by positivity, fun L hL => ?_⟩
  have he : (fun q : E => ‖q‖ ^ (-(2 : ℝ))) = (fun q => (‖q‖ ^ 2)⁻¹) := by
    funext q
    norm_num [Real.rpow_neg, Real.rpow_natCast]
  have hi := (h (2 * L) (by positivity)).1
  have hb := (h (2 * L) (by positivity)).2
  rw [he] at hi hb
  have hs : MeasurableSet {q : E | ‖q‖ ≤ L} :=
    measurableSet_le measurable_norm measurable_const
  have hsub : {q : E | ‖q‖ ≤ L} ⊆ ball 0 (2 * L) := by
    intro q hq
    rw [mem_ball_zero_iff]
    change ‖q‖ ≤ L at hq
    linarith
  refine ⟨(integrable_indicator_iff hs).mpr (hi.mono_set hsub), ?_⟩
  rw [integral_indicator hs]
  have hm := setIntegral_mono_set hi
    (Eventually.of_forall (fun q => inv_nonneg.mpr (sq_nonneg ‖q‖)))
    (Eventually.of_forall hsub)
  exact hm.trans (by simpa only [show (3 : ℝ) - 2 = 1 by norm_num,
    Real.rpow_one, mul_left_comm, mul_assoc] using hb)

/-- The actual ultraviolet kernel has squared L² mass at most C/L.
Only the given electron's genuine H¹ Fourier density enters the constant. -/
theorem responseUltravioletKernel_integrable_sq_bound
    (ψ : Spatial.OnePhonon)
    (hψ : Integrable (electronFourierSobolevDensity ψ) volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      Integrable (fun z => ‖responseUltravioletKernel ψ L z‖ ^ 2) μ₂ ∧
        (∫ z : E × E, ‖responseUltravioletKernel ψ L z‖ ^ 2 ∂μ₂) ≤ C / L := by
  obtain ⟨Cr, hCr, hr⟩ := exists_inverseFourthTail_integral_bound
  let B : ℝ := 2 * dilationAmplitude (2 * Real.pi) ^ 2 *
    (∫ k : E, electronFourierSobolevDensity ψ k)
  have hB : 0 ≤ B := by
    exact mul_nonneg (by positivity) (integral_nonneg (electronFourierSobolevDensity_nonneg ψ))
  refine ⟨B * Cr, mul_nonneg hB hCr, fun L hL => ?_⟩
  obtain ⟨hi, hb⟩ := responseKernel_integrable_sq_of_radial_bound ψ hψ
    (responseUltravioletKernel ψ L) (responseUltravioletKernel_stronglyMeasurable ψ L)
    _ (hr L hL).1 (responseUltravioletKernel_norm_sq_le ψ L)
  refine ⟨hi, hb.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (hr L hL).2 hB).trans_eq (by dsimp [B]; ring)

/-- The momentum-weighted actual cutoff kernel has squared L² mass O(L). -/
theorem responseMomentumCutoffKernel_integrable_sq_bound
    (ψ : Spatial.OnePhonon)
    (hψ : Integrable (electronFourierSobolevDensity ψ) volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L →
      Integrable (fun z => ‖responseMomentumCutoffKernel ψ L z‖ ^ 2) μ₂ ∧
        (∫ z : E × E, ‖responseMomentumCutoffKernel ψ L z‖ ^ 2 ∂μ₂) ≤ C * L := by
  obtain ⟨Cr, hCr, hr⟩ := exists_inverseSquareCutoff_integral_bound
  let B : ℝ := 2 * dilationAmplitude (2 * Real.pi) ^ 2 *
    (∫ k : E, electronFourierSobolevDensity ψ k)
  have hB : 0 ≤ B := by
    exact mul_nonneg (by positivity) (integral_nonneg (electronFourierSobolevDensity_nonneg ψ))
  refine ⟨B * Cr, mul_nonneg hB hCr, fun L hL => ?_⟩
  obtain ⟨hi, hb⟩ := responseKernel_integrable_sq_of_radial_bound ψ hψ
    (responseMomentumCutoffKernel ψ L) (responseMomentumCutoffKernel_stronglyMeasurable ψ L)
    _ (hr L hL).1 (responseMomentumCutoffKernel_norm_sq_le ψ L)
  refine ⟨hi, hb.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (hr L hL).2 hB).trans_eq (by ring)

end Spatial.Analysis
