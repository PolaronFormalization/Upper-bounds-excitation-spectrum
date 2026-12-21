import ExcitationUpperBound.Analysis.Potential.CoulombAngularIntegral
import ExcitationUpperBound.Analysis.Radial.RadialSpatialIntegrals
import StrongCoupling.Spatial.Analysis.PhaseDerivative

/-! The actual angular Coulomb integral for Newton's formula. The polar
axis is coordinate 2 of the audited E3 chart. The case of equal radii uses
the already proved integrability of the scalar endpoint singularity. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace Interval
namespace Spatial.Analysis

lemma norm_sub_spatialPolarPoint_sq {r s u θ : ℝ} (hs : 0 < s)
    (hu : u ∈ Ioo (-1 : ℝ) 1) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    ‖r • momentumAxis 2 - spatialPolarPoint s u θ‖ ^ 2 =
      r ^ 2 + s ^ 2 - 2 * r * s * u := by
  have hcoord : (spatialPolarPoint s u θ) (2 : Fin 3) = s * u := rfl
  have hi : ⟪r • momentumAxis 2, spatialPolarPoint s u θ⟫_ℝ = r * (s * u) := by
    rw [real_inner_smul_left]
    simp only [momentumAxis, EuclideanSpace.inner_single_left]
    simpa using congrArg (fun t : ℝ => r * t) hcoord
  rw [norm_sub_sq_real, norm_smul, momentumAxis_norm, mul_one,
    Real.norm_eq_abs, sq_abs, norm_spatialPolarPoint hs hu hθ, hi]
  ring

lemma inv_norm_sub_spatialPolarPoint {r s u θ : ℝ} (hs : 0 < s)
    (hu : u ∈ Ioo (-1 : ℝ) 1) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    ‖r • momentumAxis 2 - spatialPolarPoint s u θ‖⁻¹ =
      Real.coulombAngularKernel r s u := by
  have he := norm_sub_spatialPolarPoint_sq (r := r) hs hu hθ
  have hn : 0 ≤ r ^ 2 + s ^ 2 - 2 * r * s * u := by
    rw [← he]
    exact sq_nonneg _
  have hsqrt : ‖r • momentumAxis 2 - spatialPolarPoint s u θ‖ =
      Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * u) := by
    rw [← he, Real.sqrt_sq (norm_nonneg _)]
  rw [hsqrt]
  unfold Real.coulombAngularKernel
  rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg hn, ← Real.sqrt_eq_rpow]

lemma integrable_newton_angular_kernel {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Integrable (fun p : ℝ × ℝ => ‖r • momentumAxis 2 - spatialPolarPoint s p.1 p.2‖⁻¹)
      (((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi))) := by
  have hu : Integrable (Real.coulombAngularKernel r s)
      ((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1)) :=
    (Real.integrableOn_coulombAngularKernel hr hs).mono_set Ioo_subset_Icc_self
  have hθ : Integrable (fun _ : ℝ => (1 : ℝ))
      ((volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi)) := integrable_const 1
  have hp := hu.mul_prod hθ
  rw [Measure.prod_restrict] at hp ⊢
  apply hp.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  change Real.coulombAngularKernel r s p.1 * 1 = _
  rw [mul_one]
  exact (inv_norm_sub_spatialPolarPoint hs hp.1 hp.2).symm

private lemma angular_real_mass :
    (volume : Measure ℝ).real (Ioo (-Real.pi) Real.pi) = 2 * Real.pi := by
  change ((volume : Measure ℝ) (Ioo (-Real.pi) Real.pi)).toReal = _
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal
    (show 0 ≤ Real.pi - (-Real.pi) by linarith [Real.pi_pos])]
  ring

theorem integral_newton_angular_kernel {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∫ u in Ioo (-1 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi,
      ‖r • momentumAxis 2 - spatialPolarPoint s u θ‖⁻¹) =
      (4 * Real.pi) / max r s := by
  have hrow (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) :
      (∫ θ in Ioo (-Real.pi) Real.pi,
        ‖r • momentumAxis 2 - spatialPolarPoint s u θ‖⁻¹) =
      (2 * Real.pi) * Real.coulombAngularKernel r s u := by
    calc
      _ = ∫ _θ in Ioo (-Real.pi) Real.pi, Real.coulombAngularKernel r s u := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro θ hθ
        exact inv_norm_sub_spatialPolarPoint hs hu hθ
      _ = _ := by
        rw [integral_const, measureReal_restrict_apply_univ, angular_real_mass, smul_eq_mul]
  calc
    _ = ∫ u in Ioo (-1 : ℝ) 1, (2 * Real.pi) * Real.coulombAngularKernel r s u := by
      apply setIntegral_congr_fun measurableSet_Ioo
      exact hrow
    _ = (2 * Real.pi) * ∫ u in Ioo (-1 : ℝ) 1, Real.coulombAngularKernel r s u := integral_const_mul _ _
    _ = (2 * Real.pi) * ∫ u in (-1 : ℝ)..1, Real.coulombAngularKernel r s u := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
    _ = _ := Real.two_pi_mul_integral_coulombAngularKernel hr hs

end Spatial.Analysis
