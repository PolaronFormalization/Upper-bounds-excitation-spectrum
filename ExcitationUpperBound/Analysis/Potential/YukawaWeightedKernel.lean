import ExcitationUpperBound.Analysis.Potential.YukawaKernel

/-! The actual exponential Yukawa tails. The radial first-derivative density is
integrable with the same weights, without asserting a derivative at the origin
or a distributional identity before the small-sphere boundary estimate. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- The nonnegative radial density of the first derivative away from zero,
with totalized inverse powers at zero. -/
def yukawaGradientRadialDensity (μ : ℝ) (x : Spatial.EuclideanSpace3) : ℝ :=
  (4 * Real.pi)⁻¹ * Real.exp (-(Real.sqrt μ * ‖x‖)) *
    ((‖x‖ ^ 2)⁻¹ + Real.sqrt μ * ‖x‖⁻¹)

lemma yukawaGradientRadialDensity_nonneg (μ : ℝ) (x : Spatial.EuclideanSpace3) :
    0 ≤ yukawaGradientRadialDensity μ x := by
  unfold yukawaGradientRadialDensity
  positivity

lemma measurable_yukawaGradientRadialDensity (μ : ℝ) :
    Measurable (yukawaGradientRadialDensity μ) := by
  unfold yukawaGradientRadialDensity
  fun_prop

/-- Exponential weighting changes the decay rate to `√μ-a` exactly. -/
lemma weighted_yukawaKernel_eq {μ a : ℝ} (ha : a < Real.sqrt μ)
    (x : Spatial.EuclideanSpace3) :
    Real.exp (a * ‖x‖) * yukawaKernel μ x = yukawaKernel ((Real.sqrt μ - a) ^ 2) x := by
  have hb : 0 < Real.sqrt μ - a := sub_pos.mpr ha
  unfold yukawaKernel yukawaRadialProfile
  rw [Real.sqrt_sq hb.le, ← mul_div_assoc, ← Real.exp_add]
  congr 1
  congr 1
  ring

/-- Weighted derivative density is a sum of two already integrated Yukawa
profiles. This identity retains the original `√μ` in the derivative coefficient. -/
lemma weighted_yukawaGradientRadialDensity_eq {μ a : ℝ} (ha : a < Real.sqrt μ)
    (x : Spatial.EuclideanSpace3) :
    Real.exp (a * ‖x‖) * yukawaGradientRadialDensity μ x =
      (4 * Real.pi) * yukawaKernel (((Real.sqrt μ - a) / 2) ^ 2) x ^ 2 +
        Real.sqrt μ * yukawaKernel ((Real.sqrt μ - a) ^ 2) x := by
  have hb : 0 < Real.sqrt μ - a := sub_pos.mpr ha
  have hbhalf : 0 < (Real.sqrt μ - a) / 2 := div_pos hb (by norm_num)
  by_cases hx : x = 0
  · subst x
    simp [yukawaGradientRadialDensity]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hexp : Real.exp (a * ‖x‖) * Real.exp (-(Real.sqrt μ * ‖x‖)) =
      Real.exp (-((Real.sqrt μ - a) * ‖x‖)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsq : Real.exp (-(((Real.sqrt μ - a) / 2) * ‖x‖)) ^ (2 : ℕ) =
      Real.exp (-((Real.sqrt μ - a) * ‖x‖)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold yukawaGradientRadialDensity yukawaKernel yukawaRadialProfile
  rw [Real.sqrt_sq hbhalf.le, Real.sqrt_sq hb.le, div_pow, hsq]
  calc
    _ = (4 * Real.pi)⁻¹ *
        (Real.exp (a * ‖x‖) * Real.exp (-(Real.sqrt μ * ‖x‖))) *
          ((‖x‖ ^ 2)⁻¹ + Real.sqrt μ * ‖x‖⁻¹) := by ring
    _ = _ := by
      rw [hexp]
      field_simp [hn, Real.pi_ne_zero]
      <;> ring

/-- The weighted actual Yukawa kernel is integrable for the source's entire
range `0<a<√μ`. Integrability reuses the established exact radial exponential moments. -/
theorem integrable_exp_mul_yukawaKernel {μ a : ℝ} (_hμ : 0 < μ) (_ha : 0 < a)
    (haμ : a < Real.sqrt μ) :
    Integrable (fun x : Spatial.EuclideanSpace3 => Real.exp (a * ‖x‖) * yukawaKernel μ x) volume := by
  have hb : 0 < Real.sqrt μ - a := sub_pos.mpr haμ
  have he : (fun x : Spatial.EuclideanSpace3 => Real.exp (a * ‖x‖) * yukawaKernel μ x) =
      yukawaKernel ((Real.sqrt μ - a) ^ 2) :=
    funext (weighted_yukawaKernel_eq haμ)
  rw [he]
  exact yukawaKernel_integrable (sq_pos_of_pos hb)

/-- The explicit radial gradient density has a genuine integrable exponential
weight. Identifying it with a distributional gradient requires a separate boundary proof. -/
theorem integrable_exp_mul_yukawaGradientRadialDensity {μ a : ℝ}
    (_hμ : 0 < μ) (_ha : 0 < a) (haμ : a < Real.sqrt μ) :
    Integrable (fun x : Spatial.EuclideanSpace3 =>
      Real.exp (a * ‖x‖) * yukawaGradientRadialDensity μ x) volume := by
  have hb : 0 < Real.sqrt μ - a := sub_pos.mpr haμ
  have hhalf : 0 < (Real.sqrt μ - a) / 2 := div_pos hb (by norm_num)
  have hi := ((yukawaKernel_sq_integrable (sq_pos_of_pos hhalf)).const_mul (4 * Real.pi)).add
    ((yukawaKernel_integrable (sq_pos_of_pos hb)).const_mul (Real.sqrt μ))
  have he : (fun x : Spatial.EuclideanSpace3 =>
      Real.exp (a * ‖x‖) * yukawaGradientRadialDensity μ x) =
      (fun x => (4 * Real.pi) * yukawaKernel (((Real.sqrt μ - a) / 2) ^ 2) x ^ 2 +
        Real.sqrt μ * yukawaKernel ((Real.sqrt μ - a) ^ 2) x) :=
    funext (weighted_yukawaGradientRadialDensity_eq haμ)
  rw [he]
  exact hi

end Spatial.Analysis
