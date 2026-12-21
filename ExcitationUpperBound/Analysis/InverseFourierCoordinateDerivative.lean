import ExcitationUpperBound.Analysis.InverseFourierSmoothness
import StrongCoupling.Spatial.Analysis.PhaseDerivative
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The actual positive-phase inverse integral differentiates to the `ik_j`
moment integral. The hypotheses are ordinary integrability and a first moment.
-/
noncomputable section
open MeasureTheory Filter
open scoped FourierTransform InnerProductSpace
namespace Spatial.Analysis

lemma integrable_inverseFourier_coordinateMoment (f : Spatial.EuclideanSpace3 → ℂ)
    (hf : Integrable f volume)
    (hm : Integrable (fun k => ‖k‖ * ‖f k‖) volume) (j : Fin 3) :
    Integrable (fun k => Complex.I * (k j : ℂ) * f k) volume := by
  have hc : Continuous (fun k : Spatial.EuclideanSpace3 => Complex.I * (k j : ℂ)) := by
    fun_prop
  apply hm.mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  exact Eventually.of_forall (fun k : Spatial.EuclideanSpace3 => by
    change ‖Complex.I * (k j : ℂ) * f k‖ ≤ ‖k‖ * ‖f k‖
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le k j) (norm_nonneg (f k)))

private lemma integrable_inverseFourier_derivativeIntegrand
    (f : Spatial.EuclideanSpace3 → ℂ) (hf : Integrable f volume)
    (hm : Integrable (fun k => ‖k‖ * ‖f k‖) volume) :
    Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) f) volume := by
  have hmeas : AEStronglyMeasurable
      (VectorFourier.fourierSMulRight (innerSL ℝ) f) volume :=
    hf.aestronglyMeasurable.fourierSMulRight
  apply (hm.const_mul (2 * Real.pi * ‖innerSL ℝ (E := Spatial.EuclideanSpace3)‖)).mono' hmeas
  exact Eventually.of_forall (fun k => by
    simpa only [mul_assoc] using
      VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) f k)

/-- The classical coordinate derivative has the exact positive-phase multiplier `+ik_j`.
Evaluation of a continuous linear map commutes with the integrable Fourier integral;
no point evaluation on an `L²` class occurs here. -/
theorem lineDeriv_physicalFourierInvIntegral (f : Spatial.EuclideanSpace3 → ℂ)
    (hf : Integrable f volume)
    (hm : Integrable (fun k => ‖k‖ * ‖f k‖) volume)
    (x : Spatial.EuclideanSpace3) (j : Fin 3) :
    lineDeriv ℝ (physicalFourierInvIntegral f) x (momentumAxis j) =
      physicalFourierInvIntegral (fun k => Complex.I * (k j : ℂ) * f k) x := by
  let a : ℝ := 2 * Real.pi
  let c : ℂ := (dilationAmplitude (2 * Real.pi) : ℂ)
  let T : Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3 :=
    a⁻¹ • (-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3)
  let G := VectorFourier.fourierSMulRight (innerSL ℝ) f
  have hG : Integrable G volume := integrable_inverseFourier_derivativeIntegrand f hf hm
  have hT : HasFDerivAt (fun y : Spatial.EuclideanSpace3 => a⁻¹ • (-y)) T x := by
    exact (hasFDerivAt_id x).neg.const_smul a⁻¹
  have hform : physicalFourierInvIntegral f =
      (fun y : Spatial.EuclideanSpace3 => c • (𝓕 f) (a⁻¹ • (-y))) := by
    funext y
    exact physicalFourierIntegral_eq_scaled_fourier f (-y)
  have hD : HasFDerivAt (physicalFourierInvIntegral f)
      (c • ((𝓕 G) (a⁻¹ • (-x))).comp T) x := by
    rw [hform]
    exact ((Real.hasFDerivAt_fourier hf hm (a⁻¹ • (-x))).comp x hT).const_smul c
  have hfrequency : (fun k => G k (T (momentumAxis j))) =
      (fun k => Complex.I * (k j : ℂ) * f k) := by
    funext k
    have haxis : ⟪k, momentumAxis j⟫_ℝ = k j := by
      rw [momentumAxis, EuclideanSpace.inner_single_right]
      simp
    change VectorFourier.fourierSMulRight (innerSL ℝ) f k
      (a⁻¹ • (-momentumAxis j)) = _
    rw [VectorFourier.fourierSMulRight_apply]
    change -(2 * Real.pi * Complex.I) • ⟪k, a⁻¹ • (-momentumAxis j)⟫_ℝ • f k = _
    rw [inner_smul_right, inner_neg_right, haxis, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv]
    dsimp only [a]
    push_cast
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [Real.pi_ne_zero, hpiC]
    simp only [mul_assoc, mul_left_comm, mul_comm]
    exact congrArg (fun z : ℂ => f k * z) (mul_comm (Real.pi : ℂ) (k j : ℂ))
  rw [(hD.hasLineDerivAt (momentumAxis j)).lineDeriv]
  change c • ((𝓕 G) (a⁻¹ • (-x)) (T (momentumAxis j))) = _
  rw [Real.fourier_continuousLinearMap_apply hG, hfrequency]
  exact (physicalFourierIntegral_eq_scaled_fourier
    (fun k => Complex.I * (k j : ℂ) * f k) (-x)).symm

end Spatial.Analysis
