import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Operator.Mul

/-! The actual conjugate-first integral pairing on Hölder conjugate complex Lp
classes. Mathlib's bounded bilinear integral supplies the linear second slot. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace MeasureTheory.Lp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]

def conjugatePairing (g : Lp ℂ p μ) : Lp ℂ q μ →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing μ p q (star g)

theorem conjugatePairing_apply (g : Lp ℂ p μ) (u : Lp ℂ q μ) :
    conjugatePairing g u = ∫ x, star (g x) * u x ∂μ := by
  rw [conjugatePairing, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star g] with x hx
  change (star g) x * u x = _
  rw [hx]
  rfl

theorem integrable_conjugatePairing (g : Lp ℂ p μ) (u : Lp ℂ q μ) :
    Integrable (fun x => star (g x) * u x) μ :=
  (Lp.memLp g).star.integrable_mul (Lp.memLp u)

private lemma norm_star_class (g : Lp ℂ p μ) : ‖star g‖ = ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_star g), eLpNorm_star]

theorem norm_conjugatePairing_apply_le (g : Lp ℂ p μ) (u : Lp ℂ q μ) :
    ‖conjugatePairing g u‖ ≤ ‖g‖ * ‖u‖ := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  have he : conjugatePairing g u = L1.integral (B.holder 1 (star g) u) := by
    rw [conjugatePairing, ContinuousLinearMap.lpPairing_eq_integral, L1.integral_eq_integral]
    apply integral_congr_ae
    exact (B.coeFn_holder (star g) u).symm
  rw [he]
  calc
    _ ≤ ‖B.holder 1 (star g) u‖ := L1.norm_integral_le _
    _ ≤ ‖B‖ * ‖star g‖ * ‖u‖ := B.norm_holder_apply_apply_le (star g) u
    _ ≤ 1 * ‖star g‖ * ‖u‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le ℂ ℂ) (norm_nonneg _))
      (norm_nonneg _)
    _ = _ := by rw [one_mul, norm_star_class]

theorem norm_conjugatePairing_le (g : Lp ℂ p μ) :
    ‖(conjugatePairing g : Lp ℂ q μ →L[ℂ] ℂ)‖ ≤ ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_conjugatePairing_apply_le g)

end MeasureTheory.Lp
