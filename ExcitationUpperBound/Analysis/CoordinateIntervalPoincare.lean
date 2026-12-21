import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! The interval FTC/Cauchy--Schwarz estimate used on coordinate lines in
`lem:v4-local-rellich`. The coefficient is the actual interval length.
No cube Poincaré estimate is assumed. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace MeasureTheory

/-- Integral Cauchy--Schwarz for the ordinary complex norm on a finite measure. -/
theorem norm_integral_sq_le_real_measure_mul_integral_norm_sq
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {u : α → ℂ} (hu : MemLp u 2 μ) :
    ‖∫ x, u x ∂μ‖ ^ 2 ≤ μ.real univ * (∫ x, ‖u x‖ ^ 2 ∂μ) := by
  have hn : MemLp (fun x => ‖u x‖) (ENNReal.ofReal 2) μ := by simpa using hu.norm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun x => norm_nonneg (u x)))
    (Filter.Eventually.of_forall (fun _ : α => (zero_le_one : (0 : ℝ) ≤ 1)))
    hn (memLp_const (1 : ℝ))
  have hcs' : (∫ x, ‖u x‖ ∂μ) ≤
      Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) * Real.sqrt (μ.real univ) := by
    simpa only [mul_one, one_pow, Real.rpow_two, Real.one_rpow, integral_const, smul_eq_mul,
      ← Real.sqrt_eq_rpow] using hcs
  have hnorm : ‖∫ x, u x ∂μ‖ ≤
      Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) * Real.sqrt (μ.real univ) :=
    (norm_integral_le_integral_norm u).trans hcs'
  have hm : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hnorm
  rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg ‖u x‖)), Real.sq_sqrt hm] at hsq
  simpa only [mul_comm] using hsq

end MeasureTheory

namespace intervalIntegral

/-- A C¹ interval curve, with its actual derivative representative, obeys the
line estimate required in the cube proof. Endpoint differentiability is unnecessary. -/
theorem norm_sub_sq_le_length_mul_integral_sq_norm
    {f g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hfg : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hg : ContinuousOn g (Icc a b)) :
    ‖f b - f a‖ ^ 2 ≤ (b - a) * (∫ t in a..b, ‖g t‖ ^ 2) := by
  let ν : Measure ℝ := volume.restrict (Icc a b)
  have hi : Integrable g ν := hg.integrableOn_Icc
  have hsq : Integrable (fun t => ‖g t‖ ^ 2) ν := (hg.norm.pow 2).integrableOn_Icc
  have h2 : MemLp g 2 ν := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr hsq
  have hcs := norm_integral_sq_le_real_measure_mul_integral_norm_sq ν h2
  have hint : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi
  have hft := integral_eq_sub_of_hasDerivAt_of_le hab hf hfg hint
  have hset : (∫ t, g t ∂ν) = f b - f a := by
    change (∫ t in Icc a b, g t) = _
    rw [integral_Icc_eq_integral_Ioc, ← integral_of_le hab]
    exact hft
  have hset_sq : (∫ t, ‖g t‖ ^ 2 ∂ν) = ∫ t in a..b, ‖g t‖ ^ 2 := by
    change (∫ t in Icc a b, ‖g t‖ ^ 2) = _
    rw [integral_Icc_eq_integral_Ioc, integral_of_le hab]
  have hmass : ν.real univ = b - a := by
    dsimp [ν]
    rw [measureReal_restrict_apply_univ]
    change ((volume : Measure ℝ) (Icc a b)).toReal = _
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rw [hset, hset_sq, hmass] at hcs
  exact hcs

end intervalIntegral

namespace ContDiff

lemma intervalIntegrable_deriv_sq_norm {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    IntervalIntegrable (fun t => ‖deriv f t‖ ^ 2) volume a b :=
  (hf.continuous_deriv_one.norm.pow 2).intervalIntegrable a b

/-- The concrete `deriv f` version, directly applicable to smooth coordinate lines. -/
theorem norm_sub_sq_le_length_mul_integral_deriv_sq {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) {a b : ℝ} (hab : a ≤ b) :
    ‖f b - f a‖ ^ 2 ≤ (b - a) * (∫ t in a..b, ‖deriv f t‖ ^ 2) := by
  apply intervalIntegral.norm_sub_sq_le_length_mul_integral_sq_norm hab hf.continuous.continuousOn
  · intro t _
    exact (hf.differentiable (by norm_num) t).hasDerivAt
  · exact hf.continuous_deriv_one.continuousOn

end ContDiff
