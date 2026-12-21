import ExcitationUpperBound.Pekar.Functional.Functional
import ExcitationUpperBound.Analysis.Sobolev.SobolevDilation
import ExcitationUpperBound.Analysis.Translation.SpatialAffineMeasure

/-! Exact scaling of the actual Pekar interaction, with the existing
a^(-3/2)u(x/a) dilation convention. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

private lemma integral_rescale (a : ℝ) (ha : 0 < a)
    (F : Spatial.EuclideanSpace3 → ℝ) :
    (∫ x, F x) = a ^ 3 * ∫ x, F (a • x) := by
  have h := Measure.integral_comp_smul_of_nonneg
    (volume : Measure Spatial.EuclideanSpace3) F a (hR := ha.le)
  rw [physical_finrank] at h
  change (∫ x, F (a • x)) = (a ^ 3)⁻¹ * ∫ x, F x at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 ha.ne'), one_mul]

private lemma realCoulombPairing_diagonal_congr_ae
    {ρ σ : Spatial.EuclideanSpace3 → ℝ} (he : ρ =ᵐ[volume] σ) :
    realCoulombPairing ρ ρ = realCoulombPairing σ σ := by
  have hi (x : Spatial.EuclideanSpace3) :
      (∫ y, ‖x - y‖⁻¹ * ρ y) = ∫ y, ‖x - y‖⁻¹ * σ y :=
    integral_congr_ae (he.mono (fun y hy =>
      congrArg (fun r : ℝ => ‖x - y‖⁻¹ * r) hy))
  apply integral_congr_ae
  filter_upwards [he] with x hx
  change ρ x * (∫ y, ‖x - y‖⁻¹ * ρ y) = σ x * ∫ y, ‖x - y‖⁻¹ * σ y
  rw [hx, hi]

private lemma realCoulombPairing_density_dilation (a : ℝ) (ha : 0 < a)
    (ρ : Spatial.EuclideanSpace3 → ℝ) :
    realCoulombPairing (fun x => dilationAmplitude a ^ 2 * ρ (a⁻¹ • x))
      (fun x => dilationAmplitude a ^ 2 * ρ (a⁻¹ • x)) =
        a⁻¹ * realCoulombPairing ρ ρ := by
  let A := dilationAmplitude a ^ 2
  have hinner (x : Spatial.EuclideanSpace3) :
      (∫ y, ‖a • x - y‖⁻¹ * (A * ρ (a⁻¹ • y))) =
        a ^ 3 * (a⁻¹ * A) * ∫ y, ‖x - y‖⁻¹ * ρ y := by
    rw [integral_rescale a ha]
    have he : (fun y : Spatial.EuclideanSpace3 =>
        ‖a • x - a • y‖⁻¹ * (A * ρ (a⁻¹ • (a • y)))) =
        (fun y => (a⁻¹ * A) * (‖x - y‖⁻¹ * ρ y)) := by
      funext y
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg ha.le,
        mul_inv_rev, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      ring
    rw [he, integral_const_mul]
    ring
  change realCoulombPairing (fun x => A * ρ (a⁻¹ • x)) (fun x => A * ρ (a⁻¹ • x)) = _
  unfold realCoulombPairing
  rw [integral_rescale a ha]
  have he : (fun x : Spatial.EuclideanSpace3 =>
      (A * ρ (a⁻¹ • (a • x))) *
        ∫ y, ‖a • x - y‖⁻¹ * (A * ρ (a⁻¹ • y))) =
      (fun x => (A * (a ^ 3 * (a⁻¹ * A))) *
        (ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y)) := by
    funext x
    rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul, hinner]
    ring
  rw [he, integral_const_mul]
  calc
    _ = a⁻¹ * (A * a ^ 3) ^ 2 * (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) := by ring
    _ = _ := by rw [show A * a ^ 3 = 1 from dilationAmplitude_sq a ha]; ring

lemma sobolevCoulombDensity_dilation_ae (a : ℝ) (ha : 0 < a) (u : SobolevWeakSpace 1) :
    sobolevCoulombDensity (sobolevDilation a ha u) =ᵐ[volume]
      (fun x => dilationAmplitude a ^ 2 * sobolevCoulombDensity u (a⁻¹ • x)) := by
  filter_upwards [dilationClass_ae a ha (u.val (SobolevMultiIndex.zero 1))] with x hx
  change ‖(sobolevDilation a ha u).val (SobolevMultiIndex.zero 1) x‖ ^ 2 =
    dilationAmplitude a ^ 2 * ‖u.val (SobolevMultiIndex.zero 1) (a⁻¹ • x)‖ ^ 2
  rw [sobolevDilation_zeroth]
  change ‖dilationClass a ha (u.val (SobolevMultiIndex.zero 1)) x‖ ^ 2 =
    dilationAmplitude a ^ 2 * ‖u.val (SobolevMultiIndex.zero 1) (a⁻¹ • x)‖ ^ 2
  rw [hx]
  change ‖(dilationAmplitude a : ℂ) • u.val (SobolevMultiIndex.zero 1) (a⁻¹ • x)‖ ^ 2 = _
  simp only [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem pekarDensityField_dilation_norm_sq (a : ℝ) (ha : 0 < a) (u : SobolevWeakSpace 1) :
    ‖pekarDensityField (sobolevDilation a ha u)‖ ^ 2 = a⁻¹ * ‖pekarDensityField u‖ ^ 2 := by
  unfold pekarDensityField
  rw [rieszRealDensityValue_norm_sq, rieszRealDensityValue_norm_sq,
    realCoulombPairing_diagonal_congr_ae (sobolevCoulombDensity_dilation_ae a ha u),
    realCoulombPairing_density_dilation a ha]
  ring

theorem pekarElectronEnergy_dilation (a : ℝ) (ha : 0 < a) (u : SobolevWeakSpace 1) :
    pekarElectronEnergy (sobolevDilation a ha u) =
      (a⁻¹) ^ 2 * sobolevGradientNorm u ^ 2 - a⁻¹ * ‖pekarDensityField u‖ ^ 2 := by
  unfold pekarElectronEnergy
  rw [pekarDensityField_dilation_norm_sq]
  have h := sobolevDilation_gradient_energy a ha u
  have hn (v : SobolevWeakSpace 1) : sobolevGradientNorm v ^ 2 =
      ∑ j : Fin 3, ‖v.val (sobolevFirstIndex j)‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [hn, hn]
  rw [h]

end Spatial.Analysis
