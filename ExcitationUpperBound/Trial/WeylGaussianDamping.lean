import ExcitationUpperBound.Fock.Number.NumberDampedWeyl
import ExcitationUpperBound.Trial.Translation.RelativeFieldBounds

/-!
# Global Gaussian damping of the actual physical Weyl kernel

Strict number damping and the physical field separation give a Gaussian
bound valid at every translation, without squeezing covariance or a
spectral statement. Actual trial vectors are inserted using their
exponential-number preimages.
-/

noncomputable section

namespace Spatial

open Analysis Bosons
open scoped InnerProductSpace

/-- Global Gaussian localization for the exact phase-correct physical
relative Weyl kernel, evaluated on actual number-damped vectors. -/
theorem pekarRelativeWeylKernel_gaussian_bound {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr : |r| < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (α : ℝ) (P y : Spatial.EuclideanSpace3) (u v : Spatial.Bosons.BosonicFockSpace),
      ‖⟪numberDamping r hr.le u,
        Complex.exp (Complex.I * (pekarRelativePhase α P y : ℂ)) •
          fockTranslation b (-y)
            (Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y)
              (numberDamping r hr.le v))⟫_ℂ‖ ≤
        Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1) * ‖u‖ * ‖v‖ := by
  obtain ⟨c₀, hc₀, hsep⟩ := pekarRelativeField_global_lower
  let a := (1 - r ^ 2) / (2 * (1 + r ^ 2))
  have ha : 0 < a := numberDampingGaussianCoefficient_pos hr
  refine ⟨a * c₀, mul_pos ha hc₀, ?_⟩
  intro α P y u v
  have hp : ‖Complex.exp (Complex.I * (pekarRelativePhase α P y : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, Real.exp_zero]
  rw [inner_smul_right, norm_mul, hp, one_mul]
  have h := numberDamping_translated_weyl_inner_bound b r hr.le (-y)
    ((α : ℂ) • pekarRelativeField α P y) u v
  have hnorm : ‖(α : ℂ) • pekarRelativeField α P y‖ ^ 2 = α ^ 2 * ‖pekarRelativeField α P y‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hnorm] at h
  have he : Real.exp (-(a * (α ^ 2 * ‖pekarRelativeField α P y‖ ^ 2))) ≤
      Real.exp (-(a * c₀) * α ^ 2 * min (‖y‖ ^ 2) 1) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (hsep α P y) (mul_nonneg ha.le (sq_nonneg α))
    nlinarith only [hh]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (norm_nonneg u)) (norm_nonneg v))

/-- The same positive rate is uniform over an arbitrary additional Fock
translation. In particular it controls the translated and untranslated
kernels simultaneously. -/
theorem pekarRelativeWeyl_translated_gaussian_bound {J : Type*}
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (r : ℝ) (hr : |r| < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (α : ℝ) (P y z : Spatial.EuclideanSpace3) (u v : Spatial.Bosons.BosonicFockSpace),
      ‖⟪numberDamping r hr.le u,
        fockTranslation b z (Spatial.Bosons.weylUnitary ((α : ℂ) • pekarRelativeField α P y)
          (numberDamping r hr.le v))⟫_ℂ‖ ≤
        Real.exp (-c * α ^ 2 * min (‖y‖ ^ 2) 1) * ‖u‖ * ‖v‖ := by
  obtain ⟨c₀, hc₀, hsep⟩ := pekarRelativeField_global_lower
  let a := (1 - r ^ 2) / (2 * (1 + r ^ 2))
  have ha : 0 < a := numberDampingGaussianCoefficient_pos hr
  refine ⟨a * c₀, mul_pos ha hc₀, ?_⟩
  intro α P y z u v
  have h := numberDamping_translated_weyl_inner_bound b r hr.le z
    ((α : ℂ) • pekarRelativeField α P y) u v
  have hnorm : ‖(α : ℂ) • pekarRelativeField α P y‖ ^ 2 = α ^ 2 * ‖pekarRelativeField α P y‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hnorm] at h
  have he : Real.exp (-(a * (α ^ 2 * ‖pekarRelativeField α P y‖ ^ 2))) ≤
      Real.exp (-(a * c₀) * α ^ 2 * min (‖y‖ ^ 2) 1) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (hsep α P y) (mul_nonneg ha.le (sq_nonneg α))
    nlinarith only [hh]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (norm_nonneg u)) (norm_nonneg v))

end Spatial
