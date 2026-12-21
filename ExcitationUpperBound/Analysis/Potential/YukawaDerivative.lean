import ExcitationUpperBound.Analysis.Potential.YukawaWeightedKernel
import StrongCoupling.Spatial.Analysis.PhaseDerivative
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The actual classical Yukawa derivative away from zero and its integrable
radial norm. No derivative at zero or distributional derivative is asserted. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

private lemma hasFDerivAt_euclideanNorm {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Spatial.EuclideanSpace3 => ‖y‖)
      (fderiv ℝ (fun y : Spatial.EuclideanSpace3 => ‖y‖) x) x := by
  have hh := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hn : (fun y : Spatial.EuclideanSpace3 => Real.sqrt (‖y‖ ^ 2)) =
      (fun y => ‖y‖) := funext (fun y => Real.sqrt_sq (norm_nonneg y))
  rw [hn] at hh
  exact hh.differentiableAt.hasFDerivAt

/-- The source radial derivative, before composition with the spatial norm. -/
lemma hasDerivAt_yukawaRadialProfile (μ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (yukawaRadialProfile μ)
      (-((4 * Real.pi)⁻¹ * Real.exp (-(Real.sqrt μ * r)) *
        ((r ^ 2)⁻¹ + Real.sqrt μ * r⁻¹))) r := by
  have hn : HasDerivAt (fun t : ℝ => Real.exp (-(Real.sqrt μ * t)))
      (Real.exp (-(Real.sqrt μ * r)) * (-Real.sqrt μ)) r := by
    simpa only [Pi.neg_def, id_eq, mul_one] using
      (((hasDerivAt_id r).const_mul (Real.sqrt μ)).neg).exp
  have hd : HasDerivAt (fun t : ℝ => (4 * Real.pi) * t) (4 * Real.pi) r := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id r).const_mul (4 * Real.pi)
  have hh := hn.div hd (mul_ne_zero
    (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) Real.pi_ne_zero) hr.ne')
  change HasDerivAt (yukawaRadialProfile μ)
    ((Real.exp (-(Real.sqrt μ * r)) * (-Real.sqrt μ) * (4 * Real.pi * r) -
      Real.exp (-(Real.sqrt μ * r)) * (4 * Real.pi)) / (4 * Real.pi * r) ^ 2) r at hh
  have hcoef :
      (Real.exp (-(Real.sqrt μ * r)) * (-Real.sqrt μ) * (4 * Real.pi * r) -
        Real.exp (-(Real.sqrt μ * r)) * (4 * Real.pi)) / (4 * Real.pi * r) ^ 2 =
      -((4 * Real.pi)⁻¹ * Real.exp (-(Real.sqrt μ * r)) *
        ((r ^ 2)⁻¹ + Real.sqrt μ * r⁻¹)) := by
    field_simp [hr.ne', Real.pi_ne_zero]
    <;> ring
  rw [hcoef] at hh
  exact hh

/-- Actual off-origin Fréchet derivative; the derivative of the norm is the
canonical real continuous linear functional on the same Euclidean carrier. -/
theorem hasFDerivAt_yukawaKernel {μ : ℝ} (_hμ : 0 < μ)
    {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) :
    HasFDerivAt (yukawaKernel μ)
      ((-yukawaGradientRadialDensity μ x) •
        fderiv ℝ (fun y : Spatial.EuclideanSpace3 => ‖y‖) x) x := by
  have hp := hasDerivAt_yukawaRadialProfile μ (norm_pos_iff.mpr hx)
  exact hp.comp_hasFDerivAt x (hasFDerivAt_euclideanNorm hx)

lemma fderiv_yukawaKernel {μ : ℝ} (hμ : 0 < μ)
    {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) :
    fderiv ℝ (yukawaKernel μ) x = (-yukawaGradientRadialDensity μ x) •
      fderiv ℝ (fun y : Spatial.EuclideanSpace3 => ‖y‖) x :=
  (hasFDerivAt_yukawaKernel hμ hx).fderiv

/-- The ordinary derivative has exactly the source radial norm, not merely a bound. -/
theorem norm_fderiv_yukawaKernel {μ : ℝ} (hμ : 0 < μ)
    {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) :
    ‖fderiv ℝ (yukawaKernel μ) x‖ = yukawaGradientRadialDensity μ x := by
  rw [fderiv_yukawaKernel hμ hx, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (yukawaGradientRadialDensity_nonneg μ x),
    norm_fderiv_norm (hasFDerivAt_euclideanNorm hx).differentiableAt, mul_one]

/-- Unweighted integrability of the derivative's actual radial norm follows
from the accepted exact Yukawa square and first moments. -/
theorem integrable_yukawaGradientRadialDensity {μ : ℝ} (hμ : 0 < μ) :
    Integrable (yukawaGradientRadialDensity μ) volume := by
  have hb : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hhalf : 0 < Real.sqrt μ / 2 := div_pos hb (by norm_num)
  have hi := ((yukawaKernel_sq_integrable (sq_pos_of_pos hhalf)).const_mul (4 * Real.pi)).add
    ((yukawaKernel_integrable (sq_pos_of_pos hb)).const_mul (Real.sqrt μ))
  apply hi.congr
  exact Eventually.of_forall (fun x => by
    simpa only [zero_mul, Real.exp_zero, one_mul, sub_zero, Pi.add_apply] using
      (weighted_yukawaGradientRadialDensity_eq (μ := μ) (a := 0) hb x).symm)

/-- Each off-origin coordinate derivative is dominated by this same L¹ radial density. -/
lemma norm_fderiv_yukawaKernel_axis_le {μ : ℝ} (hμ : 0 < μ)
    {x : Spatial.EuclideanSpace3} (hx : x ≠ 0) (j : Fin 3) :
    ‖fderiv ℝ (yukawaKernel μ) x (momentumAxis j)‖ ≤ yukawaGradientRadialDensity μ x := by
  calc
    _ ≤ ‖fderiv ℝ (yukawaKernel μ) x‖ * ‖momentumAxis j‖ :=
      (fderiv ℝ (yukawaKernel μ) x).le_opNorm _
    _ = _ := by rw [norm_fderiv_yukawaKernel hμ hx, momentumAxis_norm, mul_one]

end Spatial.Analysis
