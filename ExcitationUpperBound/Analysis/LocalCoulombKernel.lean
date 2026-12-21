import ExcitationUpperBound.Analysis.Radial.RadialSpatialIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! The actual near Coulomb kernel and its exact three-dimensional L³ᐟ² norm.
The singular point has the usual totalized inverse value zero. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal
namespace Spatial.Analysis

private lemma lintegral_half_power (R : ℝ) (hR : 0 < R) :
    (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (1 / 2 : ℝ))) =
      ENNReal.ofReal ((2 / 3 : ℝ) * R ^ (3 / 2 : ℝ)) := by
  have hi : IntegrableOn (fun r : ℝ => r ^ (1 / 2 : ℝ)) (Ioo 0 R) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by norm_num)
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) R)] (fun r => r ^ (1 / 2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact Real.rpow_nonneg hr.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  have he := integral_rpow (a := (0 : ℝ)) (b := R)
    (r := (1 / 2 : ℝ)) (Or.inl (by norm_num))
  rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo] at he
  rw [he]
  congr 1
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), sub_zero]
  ring

/-- The source's exact near-field inverse-three-halves moment. -/
theorem lintegral_ball_inverse_three_halves (R : ℝ) (hR : 0 < R) :
    (∫⁻ x : Spatial.EuclideanSpace3 in ball 0 R,
      ENNReal.ofReal (‖x‖ ^ (-(3 / 2 : ℝ)))) =
      ENNReal.ofReal ((8 * Real.pi / 3) * R ^ (3 / 2 : ℝ)) := by
  let F : ℝ → ℝ≥0∞ := (Iio R).indicator
    (fun r => ENNReal.ofReal (r ^ (-(3 / 2 : ℝ))))
  have hF : Measurable F := Measurable.indicator
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-(3 / 2 : ℝ))))
    measurableSet_Iio
  have hprofile : (∫⁻ x : Spatial.EuclideanSpace3, F ‖x‖) =
      ∫⁻ x : Spatial.EuclideanSpace3 in ball 0 R,
        ENNReal.ofReal (‖x‖ ^ (-(3 / 2 : ℝ))) := by
    rw [← lintegral_indicator measurableSet_ball]
    apply lintegral_congr
    intro x
    change (Iio R).indicator (fun r => ENNReal.ofReal (r ^ (-(3 / 2 : ℝ)))) ‖x‖ =
      (ball (0 : Spatial.EuclideanSpace3) R).indicator
        (fun x => ENNReal.ofReal (‖x‖ ^ (-(3 / 2 : ℝ)))) x
    by_cases hx : ‖x‖ < R
    · rw [indicator_of_mem (show ‖x‖ ∈ Iio R from hx),
        indicator_of_mem (mem_ball_zero_iff.mpr hx)]
    · rw [indicator_of_notMem (show ‖x‖ ∉ Iio R from hx),
        indicator_of_notMem (show x ∉ ball (0 : Spatial.EuclideanSpace3) R from
          fun h => hx (mem_ball_zero_iff.mp h))]
  rw [← hprofile, lintegral_radial_spatial F hF]
  have hrad : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * F r) =
      ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (1 / 2 : ℝ)) := by
    calc
      _ = ∫⁻ r in Ioi (0 : ℝ), (Iio R).indicator
          (fun r => ENNReal.ofReal (r ^ (1 / 2 : ℝ))) r := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro r hr
        by_cases hlt : r < R
        · simp only [F, indicator_of_mem (show r ∈ Iio R from hlt)]
          rw [← ENNReal.ofReal_mul (sq_nonneg r)]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_add hr]
          norm_num
        · simp only [F, indicator_of_notMem (show r ∉ Iio R from hlt), mul_zero]
      _ = _ := by
        rw [setLIntegral_indicator measurableSet_Iio, Set.inter_comm, Ioi_inter_Iio]
  rw [hrad, lintegral_half_power R hR,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
  congr 1
  ring

lemma integrableOn_ball_inverse_three_halves (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun x : Spatial.EuclideanSpace3 => ‖x‖ ^ (-(3 / 2 : ℝ)))
      (ball 0 R) volume := by
  have hn : 0 ≤ᵐ[volume.restrict (ball (0 : Spatial.EuclideanSpace3) R)]
      (fun x => ‖x‖ ^ (-(3 / 2 : ℝ))) :=
    Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (norm_nonneg x) _)
  refine ⟨(measurable_norm.pow_const (-(3 / 2 : ℝ))).aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal hn).mpr
  rw [lintegral_ball_inverse_three_halves R hR]
  exact ENNReal.ofReal_lt_top

theorem integral_ball_inverse_three_halves (R : ℝ) (hR : 0 < R) :
    (∫ x : Spatial.EuclideanSpace3 in ball 0 R, ‖x‖ ^ (-(3 / 2 : ℝ))) =
      (8 * Real.pi / 3) * R ^ (3 / 2 : ℝ) := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (norm_nonneg x) _))
    (integrableOn_ball_inverse_three_halves R hR).aestronglyMeasurable,
    lintegral_ball_inverse_three_halves R hR, ENNReal.toReal_ofReal (by positivity)]

/-- The actual near kernel on the original Euclidean volume. -/
def localCoulombKernel (R : ℝ) (x : Spatial.EuclideanSpace3) : ℝ :=
  (ball 0 R).indicator (fun x => ‖x‖⁻¹) x

lemma localCoulombKernel_nonneg (R : ℝ) (x : Spatial.EuclideanSpace3) :
    0 ≤ localCoulombKernel R x := by
  exact indicator_nonneg (fun x _ => inv_nonneg.mpr (norm_nonneg x)) x

lemma measurable_localCoulombKernel (R : ℝ) : Measurable (localCoulombKernel R) :=
  measurable_norm.inv.indicator measurableSet_ball

lemma localCoulombKernel_moment (R : ℝ) (hR : 0 < R) :
    (∫⁻ x, ‖localCoulombKernel R x‖ₑ ^ (3 / 2 : ℝ)) =
      ENNReal.ofReal ((8 * Real.pi / 3) * R ^ (3 / 2 : ℝ)) := by
  rw [← lintegral_ball_inverse_three_halves R hR, ← lintegral_indicator measurableSet_ball]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ ball (0 : Spatial.EuclideanSpace3) R
  · simp only [localCoulombKernel, indicator_of_mem hx]
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      ENNReal.ofReal_rpow_of_nonneg (p := (3 / 2 : ℝ))
        (inv_nonneg.mpr (norm_nonneg x)) (by norm_num),
      ← Real.rpow_neg_eq_inv_rpow]
  · simp only [localCoulombKernel, indicator_of_notMem hx, eNorm_zero,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]

private lemma threeHalves_ne_zero : (3 / 2 : ℝ≥0∞) ≠ 0 := by
  exact ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩
private lemma threeHalves_ne_top : (3 / 2 : ℝ≥0∞) ≠ ⊤ := by finiteness

/-- Exact extended norm; no singular-integrability assumption is required. -/
theorem eLpNorm_localCoulombKernel (R : ℝ) (hR : 0 < R) :
    eLpNorm (localCoulombKernel R) (3 / 2) volume =
      ENNReal.ofReal (((8 * Real.pi / 3) ^ (2 / 3 : ℝ)) * R) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal threeHalves_ne_zero threeHalves_ne_top
    (measurable_localCoulombKernel R).aestronglyMeasurable]
  norm_num only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
  rw [localCoulombKernel_moment R hR,
    ENNReal.ofReal_rpow_of_nonneg (p := (2 / 3 : ℝ)) (by positivity) (by norm_num)]
  congr 1
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 8 * Real.pi / 3)
    (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]
  norm_num

/-- The near Coulomb kernel belongs to the actual finite-exponent Lp space. -/
theorem memLp_localCoulombKernel (R : ℝ) (hR : 0 < R) :
    MemLp (localCoulombKernel R) (3 / 2) volume := by
  rw [MemLp, eLpNorm_localCoulombKernel R hR]
  exact ENNReal.ofReal_lt_top

/-- The exact real norm used in the near-field Hölder estimate. -/
theorem toReal_eLpNorm_localCoulombKernel (R : ℝ) (hR : 0 < R) :
    (eLpNorm (localCoulombKernel R) (3 / 2) volume).toReal =
      (8 * Real.pi / 3) ^ (2 / 3 : ℝ) * R := by
  rw [eLpNorm_localCoulombKernel R hR, ENNReal.toReal_ofReal (by positivity)]

end Spatial.Analysis
