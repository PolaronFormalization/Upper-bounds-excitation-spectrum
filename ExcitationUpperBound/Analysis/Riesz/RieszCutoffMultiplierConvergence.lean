import ExcitationUpperBound.Analysis.Riesz.RieszFourierTestBound
import ExcitationUpperBound.Analysis.Riesz.RieszHeatMultiplier
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual L² convergence of the source's finite-time multipliers on compact
tests. All representatives use the ordinary Fourier transform of that given test. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace Spatial.Analysis

private def rieszMultiplierLower (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private def rieszMultiplierUpper (n : ℕ) : ℝ := (n : ℝ) + 1
private lemma rieszMultiplierLower_pos (n : ℕ) : 0 < rieszMultiplierLower n := by
  unfold rieszMultiplierLower
  positivity
private lemma rieszMultiplierLower_le_upper (n : ℕ) : rieszMultiplierLower n ≤ rieszMultiplierUpper n := by
  unfold rieszMultiplierLower rieszMultiplierUpper
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]

private lemma stronglyMeasurable_rieszCutoff_norm (ε R : ℝ) :
    StronglyMeasurable (fun p : Spatial.EuclideanSpace3 => rieszHeatCutoffMultiplier ε R ‖p‖) := by
  have h₁ : Measurable (fun q : Spatial.EuclideanSpace3 × ℝ => q.2 ^ (-(1 : ℝ) / 2)) :=
    measurable_snd.pow_const _
  have h₂ : Measurable (fun q : Spatial.EuclideanSpace3 × ℝ => Real.exp (-q.2 * ‖q.1‖ ^ 2)) := by
    fun_prop
  have hm : Measurable (fun q : Spatial.EuclideanSpace3 × ℝ =>
      q.2 ^ (-(1 : ℝ) / 2) * Real.exp (-q.2 * ‖q.1‖ ^ 2)) := by
    simpa only [Pi.mul_def] using h₁.mul h₂
  have hi := hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc ε R))
  change StronglyMeasurable (fun p : Spatial.EuclideanSpace3 => (1 / Real.sqrt Real.pi) *
    ∫ t in Icc ε R, t ^ (-(1 : ℝ) / 2) * Real.exp (-t * ‖p‖ ^ 2))
  exact hi.const_mul _

/-- The actual frequency representative of the finite-time cutoff applied to a test. -/
def rieszCutoffFourierTest (n : ℕ) (φ : CompactSchwartzTest) (p : Spatial.EuclideanSpace3) : ℂ :=
  rieszHeatCutoffMultiplier (rieszMultiplierLower n) (rieszMultiplierUpper n) ‖p‖ •
    physicalFourierIntegral φ.val p

/-- The actual inverse-radius Fourier representative for that same compact test. -/
def rieszInverseRadiusFourierTest (φ : CompactSchwartzTest) (p : Spatial.EuclideanSpace3) : ℂ :=
  (‖p‖⁻¹ : ℝ) • physicalFourierIntegral φ.val p

private lemma stronglyMeasurable_testFourier (φ : CompactSchwartzTest) :
    StronglyMeasurable (physicalFourierIntegral φ.val) := by
  have he : physicalFourierIntegral φ.val = (schwartzPhysicalFourier φ.val : Spatial.EuclideanSpace3 → ℂ) :=
    funext (fun p => (schwartzPhysicalFourier_apply φ.val p).symm)
  rw [he]
  exact (schwartzPhysicalFourier φ.val).continuous.stronglyMeasurable

private lemma stronglyMeasurable_rieszCutoffFourierTest (n : ℕ) (φ : CompactSchwartzTest) :
    StronglyMeasurable (rieszCutoffFourierTest n φ) := by
  change StronglyMeasurable (fun p =>
    rieszHeatCutoffMultiplier (rieszMultiplierLower n) (rieszMultiplierUpper n) ‖p‖ •
      physicalFourierIntegral φ.val p)
  simpa only [Pi.smul_def'] using
    (stronglyMeasurable_rieszCutoff_norm _ _).smul (stronglyMeasurable_testFourier φ)

private lemma stronglyMeasurable_rieszInverseRadiusFourierTest (φ : CompactSchwartzTest) :
    StronglyMeasurable (rieszInverseRadiusFourierTest φ) := by
  change StronglyMeasurable (fun p : Spatial.EuclideanSpace3 => (‖p‖⁻¹ : ℝ) • physicalFourierIntegral φ.val p)
  have hm : Measurable (fun p : Spatial.EuclideanSpace3 => (‖p‖⁻¹ : ℝ)) := measurable_norm.fun_inv
  simpa only [Pi.smul_def'] using
    hm.stronglyMeasurable.smul (stronglyMeasurable_testFourier φ)

private lemma rieszCutoffFourierTest_bounds (n : ℕ) (φ : CompactSchwartzTest)
    {p : Spatial.EuclideanSpace3} (hp : p ≠ 0) :
    ‖rieszCutoffFourierTest n φ p‖ ≤ ‖rieszInverseRadiusFourierTest φ p‖ ∧
    ‖rieszCutoffFourierTest n φ p - rieszInverseRadiusFourierTest φ p‖ ≤
      ‖rieszInverseRadiusFourierTest φ p‖ := by
  let m := rieszHeatCutoffMultiplier (rieszMultiplierLower n) (rieszMultiplierUpper n) ‖p‖
  have hm : 0 ≤ m := rieszHeatCutoffMultiplier_nonneg (rieszMultiplierLower_pos n) ‖p‖
  have hb : m ≤ ‖p‖⁻¹ := rieszHeatCutoffMultiplier_le (rieszMultiplierLower_pos n)
    (rieszMultiplierLower_le_upper n) (norm_pos_iff.mpr hp)
  have hd : |m - ‖p‖⁻¹| ≤ ‖p‖⁻¹ := abs_le.mpr ⟨by linarith, by linarith⟩
  constructor
  · change ‖m • physicalFourierIntegral φ.val p‖ ≤ ‖(‖p‖⁻¹ : ℝ) • physicalFourierIntegral φ.val p‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hm,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg p))]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  · change ‖m • physicalFourierIntegral φ.val p - (‖p‖⁻¹ : ℝ) • physicalFourierIntegral φ.val p‖ ≤ _
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    change |m - ‖p‖⁻¹| * ‖physicalFourierIntegral φ.val p‖ ≤ ‖(‖p‖⁻¹ : ℝ) • physicalFourierIntegral φ.val p‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg p))]
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)

lemma memLp_rieszCutoffFourierTest (n : ℕ) (φ : CompactSchwartzTest) :
    MemLp (rieszCutoffFourierTest n φ) 2 volume := by
  apply (memLp_inverse_radius_physicalFourier_test φ).of_le
    (stronglyMeasurable_rieszCutoffFourierTest n φ).aestronglyMeasurable
  have hn : ∀ᵐ p : Spatial.EuclideanSpace3 ∂volume, p ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hn] with p hp
  exact (rieszCutoffFourierTest_bounds n φ hp).1

lemma tendsto_eLpNorm_rieszCutoffFourierTest_sub (φ : CompactSchwartzTest) :
    Tendsto (fun n : ℕ => eLpNorm
      (rieszCutoffFourierTest n φ - rieszInverseRadiusFourierTest φ) 2 volume) atTop (𝓝 0) := by
  have hlim : MemLp (rieszInverseRadiusFourierTest φ) 2 volume := memLp_inverse_radius_physicalFourier_test φ
  have hD : Tendsto (fun n : ℕ => ∫⁻ p,
      ‖rieszCutoffFourierTest n φ p - rieszInverseRadiusFourierTest φ p‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
    suffices Tendsto (fun n : ℕ => ∫⁻ p,
        ‖rieszCutoffFourierTest n φ p - rieszInverseRadiusFourierTest φ p‖ₑ ^ (2 : ℝ))
        atTop (𝓝 (∫⁻ _p : Spatial.EuclideanSpace3, (0 : ℝ≥0∞))) by simpa only [lintegral_zero] using this
    apply tendsto_lintegral_of_dominated_convergence (fun p => ‖rieszInverseRadiusFourierTest φ p‖ₑ ^ (2 : ℝ))
    · intro n
      have hm : Measurable (fun p =>
          ‖rieszCutoffFourierTest n φ p - rieszInverseRadiusFourierTest φ p‖ₑ) := by
        simpa only [Pi.sub_def] using
          ((stronglyMeasurable_rieszCutoffFourierTest n φ).sub
            (stronglyMeasurable_rieszInverseRadiusFourierTest φ)).measurable.eNorm
      simpa only [Function.comp_def] using
        (ENNReal.continuous_rpow_const (y := (2 : ℝ))).measurable.comp hm
    · intro n
      have hn : ∀ᵐ p : Spatial.EuclideanSpace3 ∂volume, p ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hn] with p hp
      exact ENNReal.rpow_le_rpow ((eNorm_le_iff_norm_le).mpr (rieszCutoffFourierTest_bounds n φ hp).2)
        (by norm_num)
    · simpa only [ENNReal.toReal_ofNat] using
        (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hlim.eLpNorm_lt_top).ne
    · have hn : ∀ᵐ p : Spatial.EuclideanSpace3 ∂volume, p ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hn] with p hp
      have ht : Tendsto (fun n => rieszCutoffFourierTest n φ p) atTop
          (𝓝 (rieszInverseRadiusFourierTest φ p)) := by
        exact (tendsto_rieszHeatCutoffMultiplier (norm_pos_iff.mpr hp)).smul
          (tendsto_const_nhds (x := physicalFourierIntegral φ.val p))
      have hz := ht.sub (tendsto_const_nhds (x := rieszInverseRadiusFourierTest φ p))
      have he := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp hz.eNorm
      simpa only [Function.comp_def, sub_self, eNorm_zero,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using he
  have hm (n : ℕ) := ((memLp_rieszCutoffFourierTest n φ).sub hlim).aestronglyMeasurable
  have ht := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp hD
  simpa only [Function.comp_def, Pi.sub_apply,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hm _), ENNReal.toReal_ofNat,
    ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using ht

/-- Actual convergence of canonical L² classes of the finite-time multipliers. -/
theorem tendsto_rieszCutoffFourierTest_toLp (φ : CompactSchwartzTest) :
    Tendsto (fun n : ℕ => (memLp_rieszCutoffFourierTest n φ).toLp (rieszCutoffFourierTest n φ))
      atTop (𝓝 ((memLp_inverse_radius_physicalFourier_test φ).toLp (rieszInverseRadiusFourierTest φ))) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (rieszCutoffFourierTest · φ)
    (fun n => memLp_rieszCutoffFourierTest n φ) (rieszInverseRadiusFourierTest φ)
    (memLp_inverse_radius_physicalFourier_test φ)).mpr (tendsto_eLpNorm_rieszCutoffFourierTest_sub φ)

end Spatial.Analysis
