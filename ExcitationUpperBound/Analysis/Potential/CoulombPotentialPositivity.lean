import ExcitationUpperBound.Analysis.Potential.CoulombPotentialBound
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Strict positivity for nonzero nonnegative density classes. A change at the
single singular point is harmless; pointwise nonzeroness alone is not assumed. -/
noncomputable section
open MeasureTheory Filter

namespace MeasureTheory

/-- An almost-everywhere strictly positive kernel preserves strict positivity of a
nonnegative, nonzero AE class whenever the actual product is integrable. -/
lemma integral_pos_of_ae_pos_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {k ρ : α → ℝ} (hk : ∀ᵐ y ∂μ, 0 < k y) (hρ : ∀ᵐ y ∂μ, 0 ≤ ρ y)
    (hne : ¬ ρ =ᵐ[μ] 0) (hi : Integrable (fun y => k y * ρ y) μ) :
    0 < ∫ y, k y * ρ y ∂μ := by
  have hn : ∀ᵐ y ∂μ, 0 ≤ k y * ρ y := by
    filter_upwards [hk, hρ] with y hky hρy
    exact mul_nonneg hky.le hρy
  have hprod : ¬ (fun y => k y * ρ y) =ᵐ[μ] 0 := by
    intro hz
    apply hne
    filter_upwards [hk, hz] with y hky hzy
    exact (mul_eq_zero.mp hzy).resolve_left (ne_of_gt hky)
  apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
  intro heq
  exact hprod ((integral_eq_zero_iff_of_nonneg_ae hn hi).mp heq.symm)

end MeasureTheory

namespace Spatial.Analysis

/-- The real density's actual complex Coulomb integrand has this literal real part. -/
lemma real_coulombIntegrand_re (ρ : Spatial.EuclideanSpace3 → ℝ)
    (x y : Spatial.EuclideanSpace3) :
    (((‖x - y‖⁻¹ : ℂ) * (ρ y : ℂ)).re) = ‖x - y‖⁻¹ * ρ y := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma integrable_real_coulombIntegrand {ρ : Spatial.EuclideanSpace3 → ℝ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) (x : Spatial.EuclideanSpace3) :
    Integrable (fun y => ‖x - y‖⁻¹ * ρ y) volume := by
  have hi := integrable_coulombPotential h₁.ofReal h₃.ofReal x
  have hr := Complex.reCLM.integrable_comp hi
  change Integrable (fun y : Spatial.EuclideanSpace3 =>
    (((‖x - y‖ : ℂ)⁻¹ * (ρ y : ℂ)).re)) volume at hr
  have he : (fun y : Spatial.EuclideanSpace3 => (((‖x - y‖ : ℂ)⁻¹ * (ρ y : ℂ)).re)) =
      (fun y => ‖x - y‖⁻¹ * ρ y) := by
    funext y
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [he] at hr
  exact hr

/-- The actual complex lift of a real density has an ordinary real Coulomb value. -/
lemma coulombPotential_ofReal {ρ : Spatial.EuclideanSpace3 → ℝ}
    (x : Spatial.EuclideanSpace3) :
    coulombPotential (fun y => (ρ y : ℂ)) x =
      ((∫ y, ‖x - y‖⁻¹ * ρ y : ℝ) : ℂ) := by
  unfold coulombPotential
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by
    change (‖x - y‖ : ℂ)⁻¹ * (ρ y : ℂ) = _
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul])

/-- The inverse-distance kernel is positive off its one null singular point. -/
lemma ae_pos_inverse_distance (x : Spatial.EuclideanSpace3) :
    ∀ᵐ y : Spatial.EuclideanSpace3 ∂volume, 0 < ‖x - y‖⁻¹ := by
  have hne : ∀ᵐ y : Spatial.EuclideanSpace3 ∂volume, y ≠ x := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with y hy
  exact inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy)))

/-- Strict positivity depends on nonzero AE density, exactly as for its L¹ class. -/
theorem coulombPotential_ofReal_re_pos {ρ : Spatial.EuclideanSpace3 → ℝ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume)
    (hρ : ∀ᵐ y ∂volume, 0 ≤ ρ y) (hne : ¬ ρ =ᵐ[volume] 0)
    (x : Spatial.EuclideanSpace3) :
    0 < (coulombPotential (fun y => (ρ y : ℂ)) x).re := by
  rw [coulombPotential_ofReal, Complex.ofReal_re]
  exact integral_pos_of_ae_pos_mul (ae_pos_inverse_distance x) hρ hne
    (integrable_real_coulombIntegrand h₁ h₃ x)

lemma coulombPotential_ofReal_im (ρ : Spatial.EuclideanSpace3 → ℝ)
    (x : Spatial.EuclideanSpace3) :
    (coulombPotential (fun y => (ρ y : ℂ)) x).im = 0 := by
  rw [coulombPotential_ofReal, Complex.ofReal_im]

end Spatial.Analysis
