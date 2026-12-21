import ExcitationUpperBound.Analysis.CompactSobolevIntegral
import ExcitationUpperBound.Analysis.CompactTestProfiles
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The fourth-power and Hölder components of the compact `L⁶` Sobolev estimate.
The final `L⁶` norm cancellation and three-variable arithmetic--geometric mean step remain separate. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ContDiff InnerProductSpace
namespace Spatial.Analysis

/-- `|φ|⁴` is smooth even at its zeros and belongs to the actual compact test carrier. -/
def compactSobolevFourthPower (φ : CompactSchwartzTest) : CompactSchwartzTest :=
  CompactSchwartzTest.ofRealFunction (fun x => (‖φ.val x‖ ^ 2) ^ 2)
    (((contDiff_norm_sq ℝ).comp (φ.val.smooth (⊤ : ℕ∞))).pow 2)
    (φ.property.norm.comp_left (g := fun r : ℝ => (r ^ 2) ^ 2) (by norm_num))

@[simp] lemma compactSobolevFourthPower_apply (φ : CompactSchwartzTest)
    (x : Spatial.EuclideanSpace3) :
    (compactSobolevFourthPower φ).val x = (((‖φ.val x‖ ^ 2) ^ 2 : ℝ) : ℂ) := rfl

lemma compactSobolevFourthPower_norm (φ : CompactSchwartzTest) (x : Spatial.EuclideanSpace3) :
    ‖(compactSobolevFourthPower φ).val x‖ = ‖φ.val x‖ ^ 4 := by
  rw [compactSobolevFourthPower_apply, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  ring

lemma compactSobolevFourthPower_eNorm (φ : CompactSchwartzTest) (x : Spatial.EuclideanSpace3) :
    ‖(compactSobolevFourthPower φ).val x‖ₑ = ‖φ.val x‖ₑ ^ 4 := by
  rw [← ofReal_norm, compactSobolevFourthPower_norm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The exact coordinate derivative follows by differentiating the real norm square twice. -/
lemma compactSobolevFourthPower_coordinateDerivative (φ : CompactSchwartzTest)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    (CompactSchwartzTest.coordinateDerivative j (compactSobolevFourthPower φ)).val x =
      ((4 * ‖φ.val x‖ ^ 2 *
        ⟪φ.val x, (CompactSchwartzTest.coordinateDerivative j φ).val x⟫_ℝ : ℝ) : ℂ) := by
  have hline : HasDerivAt (fun t : ℝ => φ.val (x + t • momentumAxis j))
      ((CompactSchwartzTest.coordinateDerivative j φ).val x) 0 := by
    simpa only [zero_smul, add_zero, CompactSchwartzTest.coordinateDerivative_apply] using
      Differentiable.segment_hasDerivAt ((φ.val.smooth 1).differentiable (by norm_num))
        x (momentumAxis j) 0
  have hfour : HasDerivAt (fun t : ℝ => (‖φ.val (x + t • momentumAxis j)‖ ^ 2) ^ 2)
      (4 * ‖φ.val x‖ ^ 2 *
        ⟪φ.val x, (CompactSchwartzTest.coordinateDerivative j φ).val x⟫_ℝ) 0 := by
    convert hline.norm_sq.pow 2 using 1 <;>
      simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] <;> ring
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hfour
  have he := compact_coordinate_line_deriv (compactSobolevFourthPower φ) j x 0
  simp only [zero_smul, add_zero] at he
  change fderiv ℝ (compactSobolevFourthPower φ).val x (momentumAxis j) = _
  exact he.symm.trans hc.deriv

lemma compactSobolevFourthPower_derivative_norm_le (φ : CompactSchwartzTest)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    ‖(CompactSchwartzTest.coordinateDerivative j (compactSobolevFourthPower φ)).val x‖ ≤
      4 * ‖φ.val x‖ ^ 3 * ‖(CompactSchwartzTest.coordinateDerivative j φ).val x‖ := by
  calc
    _ = (4 * ‖φ.val x‖ ^ 2) *
        |⟪φ.val x, (CompactSchwartzTest.coordinateDerivative j φ).val x⟫_ℝ| := by
      rw [compactSobolevFourthPower_coordinateDerivative, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (4 * ‖φ.val x‖ ^ 2) *
        (‖φ.val x‖ * ‖(CompactSchwartzTest.coordinateDerivative j φ).val x‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    _ = _ := by ring

lemma compactSobolevFourthPower_derivative_eNorm_le (φ : CompactSchwartzTest)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    compactSobolevDerivativeNorm (compactSobolevFourthPower φ) j x ≤
      (4 : ℝ≥0∞) * ‖φ.val x‖ₑ ^ 3 * compactSobolevDerivativeNorm φ j x := by
  have h := ENNReal.ofReal_le_ofReal (compactSobolevFourthPower_derivative_norm_le φ j x)
  simpa only [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * ‖φ.val x‖ ^ 3),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, compactSobolevDerivativeNorm] using h

/-- Cauchy--Schwarz for the exact fourth-power derivative, expressed as nonnegative integrals. -/
theorem compactSobolevFourthPower_derivative_integral_le (φ : CompactSchwartzTest) (j : Fin 3) :
    (∫⁻ x, compactSobolevDerivativeNorm (compactSobolevFourthPower φ) j x) ≤
      4 * (∫⁻ x, ‖φ.val x‖ₑ ^ (6 : ℕ)) ^ (1 / 2 : ℝ) *
        (∫⁻ x, compactSobolevDerivativeNorm φ j x ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
  have hu : Measurable (fun x : Spatial.EuclideanSpace3 => ‖φ.val x‖ₑ) :=
    φ.val.continuous.measurable.eNorm
  have hd := measurable_compactSobolevDerivativeNorm φ j
  have h6 (u : ℝ≥0∞) : (u ^ (6 : ℕ)) ^ (1 / 2 : ℝ) = u ^ (3 : ℕ) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h2 (u : ℝ≥0∞) : (u ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = u := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hcs : (∫⁻ x, ‖φ.val x‖ₑ ^ (3 : ℕ) * compactSobolevDerivativeNorm φ j x) ≤
      (∫⁻ x, ‖φ.val x‖ₑ ^ (6 : ℕ)) ^ (1 / 2 : ℝ) *
        (∫⁻ x, compactSobolevDerivativeNorm φ j x ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
    have h := ENNReal.lintegral_mul_norm_pow_le (μ := (volume : Measure Spatial.EuclideanSpace3))
      (hu.pow_const (6 : ℕ)).aemeasurable (hd.pow_const (2 : ℕ)).aemeasurable
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simpa only [h6, h2] using h
  calc
    _ ≤ ∫⁻ x, (4 : ℝ≥0∞) * (‖φ.val x‖ₑ ^ (3 : ℕ) * compactSobolevDerivativeNorm φ j x) :=
      lintegral_mono (fun x => by
        simpa only [mul_assoc] using compactSobolevFourthPower_derivative_eNorm_le φ j x)
    _ = 4 * ∫⁻ x, ‖φ.val x‖ₑ ^ (3 : ℕ) * compactSobolevDerivativeNorm φ j x :=
      lintegral_const_mul _ ((hu.pow_const (3 : ℕ)).mul hd)
    _ ≤ 4 * ((∫⁻ x, ‖φ.val x‖ₑ ^ (6 : ℕ)) ^ (1 / 2 : ℝ) *
        (∫⁻ x, compactSobolevDerivativeNorm φ j x ^ (2 : ℕ)) ^ (1 / 2 : ℝ)) :=
      mul_le_mul' le_rfl hcs
    _ = _ := (mul_assoc _ _ _).symm

/-- Substitution of the actual fourth-power test turns the three-halves integral into the sixth moment. -/
lemma compactSobolevFourthPower_three_halves_integral (φ : CompactSchwartzTest) :
    (∫⁻ x, ‖(compactSobolevFourthPower φ).val x‖ₑ ^ (3 / 2 : ℝ)) =
      ∫⁻ x, ‖φ.val x‖ₑ ^ (6 : ℕ) := by
  apply lintegral_congr
  intro x
  rw [compactSobolevFourthPower_eNorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The already verified three-halves inequality applied to the smooth fourth-power test. -/
theorem compactSobolev_sixth_integral_le_fourth_derivatives (φ : CompactSchwartzTest) :
    (∫⁻ x, ‖φ.val x‖ₑ ^ (6 : ℕ)) ≤
      (∫⁻ x, compactSobolevDerivativeNorm (compactSobolevFourthPower φ) 0 x) ^ (1 / 2 : ℝ) *
        (∫⁻ x, compactSobolevDerivativeNorm (compactSobolevFourthPower φ) 1 x) ^ (1 / 2 : ℝ) *
        (∫⁻ x, compactSobolevDerivativeNorm (compactSobolevFourthPower φ) 2 x) ^ (1 / 2 : ℝ) := by
  have h := compactSobolev_three_halves_integral (compactSobolevFourthPower φ)
  rw [compactSobolevFourthPower_three_halves_integral] at h
  exact h

end Spatial.Analysis
