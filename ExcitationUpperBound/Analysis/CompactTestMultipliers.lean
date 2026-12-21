module
public import ExcitationUpperBound.Analysis.CompactSchwartzTests
public import StrongCoupling.Spatial.Analysis.L2Quotient
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Smooth coefficients act on compact tests without requiring bounds beyond
those explicitly used by the represented multiplier. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis
namespace CompactSchwartzTest

/-- A smooth coefficient times a compact test is a test, even if the coefficient
itself has no compact support and is not bounded. -/
def mulSmooth (b : Spatial.EuclideanSpace3 → ℂ) (hb : ContDiff ℝ ∞ b)
    (φ : CompactSchwartzTest) : CompactSchwartzTest :=
  ofFunction (fun x => b x * φ.val x) (hb.mul (φ.val.smooth (⊤ : ℕ∞))) φ.property.mul_left

@[simp] lemma mulSmooth_apply (b : Spatial.EuclideanSpace3 → ℂ)
    (hb : ContDiff ℝ ∞ b) (φ : CompactSchwartzTest) (x : Spatial.EuclideanSpace3) :
    (mulSmooth b hb φ).val x = b x * φ.val x := rfl

lemma coordinateDerivative_mulSmooth_apply (b : Spatial.EuclideanSpace3 → ℂ)
    (hb : ContDiff ℝ ∞ b) (φ : CompactSchwartzTest) (j : Fin 3)
    (x : Spatial.EuclideanSpace3) :
    (coordinateDerivative j (mulSmooth b hb φ)).val x =
      fderiv ℝ b x (momentumAxis j) * φ.val x +
        b x * (coordinateDerivative j φ).val x := by
  change fderiv ℝ (fun y => b y * φ.val y) x (momentumAxis j) = _
  rw [fderiv_fun_mul (hb.differentiable (by simp)).differentiableAt φ.val.differentiableAt]
  simp only [_root_.add_apply, _root_.smul_apply,
    smul_eq_mul, coordinateDerivative_apply]
  ring

/-- The test operation agrees with the existing maximal multiplier, using only
an explicit bound on the zeroth coefficient. -/
lemma toLp_mulSmooth (b : Spatial.EuclideanSpace3 → ℂ) (hb : ContDiff ℝ ∞ b)
    {C : ℝ} (hC : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖b x‖ ≤ C)
    (φ : CompactSchwartzTest) :
    toLp 2 (mulSmooth b hb φ) = boundedMultiplier b hb.continuous.measurable hC (toLp 2 φ) := by
  apply Lp.ext
  filter_upwards [toLp_ae 2 (mulSmooth b hb φ), toLp_ae 2 φ,
    boundedMultiplier_ae b hb.continuous.measurable hC (toLp 2 φ)] with x hp hφ hm
  rw [hp, mulSmooth_apply, ← hm, hφ, smul_eq_mul]

lemma contDiff_star_coefficient (b : Spatial.EuclideanSpace3 → ℂ)
    (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (fun x => star (b x)) := by
  simpa only [Function.comp_def, Complex.conjCLE_apply, starRingEnd_apply] using
    (Complex.conjCLE.contDiff.comp hb)

/-- Moving a complex coefficient into the first test slot conjugates it. -/
lemma inner_mulSmooth_star (b : Spatial.EuclideanSpace3 → ℂ) (hb : ContDiff ℝ ∞ b)
    {C : ℝ} (hC : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖b x‖ ≤ C)
    (φ : CompactSchwartzTest) (u : Spatial.OnePhonon) :
    ⟪toLp 2 (mulSmooth (fun x => star (b x)) (contDiff_star_coefficient b hb) φ), u⟫_ℂ =
      ⟪toLp 2 φ, boundedMultiplier b hb.continuous.measurable hC u⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [toLp_ae 2 (mulSmooth (fun x => star (b x))
      (contDiff_star_coefficient b hb) φ), toLp_ae 2 φ,
    boundedMultiplier_ae b hb.continuous.measurable hC u] with x hp hφ hm
  rw [hp, mulSmooth_apply, ← hm, hφ]
  change ⟪star (b x) • φ.val x, u x⟫_ℂ = ⟪φ.val x, b x • u x⟫_ℂ
  rw [inner_smul_left, inner_smul_right]
  simp only [starRingEnd_apply, star_star]

end CompactSchwartzTest
end Spatial.Analysis
