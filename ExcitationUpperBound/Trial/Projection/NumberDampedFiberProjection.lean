import ExcitationUpperBound.Trial.Projection.FiberProjectionOverlap
import ExcitationUpperBound.Trial.WeylGaussianDamping
import ExcitationUpperBound.Analysis.NormTranslationCorrelation
import ExcitationUpperBound.Analysis.Gaussian.GaussianLocalization

/-!
# Physical projection of a number-damped electron--phonon section

This estimates the original Bochner projection directly. The main term
uses the true L² electron norm; the exterior term uses the true L¹ norm.
It applies to the localized reduced-inverse correction as soon as its
explicit number-damping preimage has been inserted.
-/

noncomputable section

namespace Spatial

open Analysis Bosons MeasureTheory
open scoped InnerProductSpace

/-- Uniform localization for arbitrary damped L¹∩L² electron--phonon
sections, with the exact exterior envelope retained. -/
theorem numberDampedFiberProjection_norm_sq {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr : |r| < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (α : ℝ), 0 < α → ∀ (P : Spatial.EuclideanSpace3)
      (Z : Lp Spatial.Bosons.BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3)), Integrable Z →
      ‖fiberTrialProjection b P (pekarCoherentDisplacement α P)
        (fun x => numberDamping r hr.le (Z x))‖ ^ 2 ≤
        ‖Z‖ ^ 2 * (α ^ 3)⁻¹ * gaussianMoment (V := Spatial.EuclideanSpace3) 0 c +
          Real.exp (-c * α ^ 2) * (∫ x, ‖Z x‖) ^ 2 := by
  obtain ⟨c, hc, hkernel⟩ := pekarRelativeWeylKernel_gaussian_bound b r hr
  refine ⟨c, hc, ?_⟩
  intro α hα P Z hZ
  let F : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace := fun x => numberDamping r hr.le (Z x)
  have hF : Integrable F := (numberDamping r hr.le).integrable_comp hZ
  let K : Spatial.EuclideanSpace3 → ℂ := fun y =>
    ∫ x, ⟪F x, relativeFiberTranslation b P (pekarCoherentDisplacement α P) y (F (x + y))⟫_ℂ
  have hK : Integrable K := (relativeFiberOverlap_integrable b P _ hF hF).integral_prod_right
  have hbound (y : Spatial.EuclideanSpace3) :
      ‖K y‖ ≤ normTranslationCorrelation Z y *
        Real.exp (-(α ^ 2 * (c * min (‖y‖ ^ 2) 1))) := by
    have hdom := (normTranslationCorrelation_integrand_integrable Z y).const_mul
      (Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1))
    calc
      _ ≤ ∫ x, Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1) *
          (‖Z x‖ * ‖Z (x + y)‖) := by
        apply norm_integral_le_of_norm_le hdom
        filter_upwards [] with x
        simpa only [F, relativeFiberTranslation_pekar, mul_assoc] using hkernel α P y (Z x) (Z (x + y))
      _ = _ := by
        rw [integral_const_mul]
        change Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1) * normTranslationCorrelation Z y = _
        have he : -c * α ^ 2 * min (‖y‖ ^ 2) 1 = -(α ^ 2 * (c * min (‖y‖ ^ 2) 1)) := by ring
        rw [he, mul_comm]
  have h := gaussian_localized_integrable_and_integral_bound K hK.aestronglyMeasurable
    (fun y => c * min (‖y‖ ^ 2) 1) (normTranslationCorrelation Z) 0
    hc hα (sq_nonneg ‖Z‖) (fun _ => le_rfl)
    (fun y => ⟨normTranslationCorrelation_nonneg Z y, normTranslationCorrelation_le Z y⟩)
    (by simpa only [pow_zero, one_mul] using normTranslationCorrelation_integrable Z hZ)
    (Filter.Eventually.of_forall (fun y => by simpa only [pow_zero, one_mul] using hbound y))
  have hnorm : ‖fiberTrialProjection b P (pekarCoherentDisplacement α P) F‖ ^ 2 = ‖∫ y, K y‖ := by
    rw [← fiberTrialProjection_inner b P _ hF hF, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  rw [hnorm]
  simpa only [Spatial.EuclideanSpace3, finrank_euclideanSpace, Fintype.card_fin, add_zero,
    pow_zero, one_mul, normTranslationCorrelation_integral Z hZ] using h.2

end Spatial
