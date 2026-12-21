import StrongCoupling.Spatial.Energy.PhysicalVariationalInputs
import Mathlib.Tactic.Ring

/-! Exact energy expansion for a corrected trial in the ambient form domain. -/

namespace Spatial

open Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The mixed terms of a Hermitian form combine to twice their real part. -/
theorem hermitianForm_energy_sub_real_smul (q : Spatial.Operators.AlgebraicForm E)
    (hq : ∀ u v, q u v = star (q v u)) (u v : E) (c : ℝ) :
    SpatialVariational.energy q (u - (c : ℂ) • v) =
      SpatialVariational.energy q u - 2 * c * (q u v).re + c ^ 2 * SpatialVariational.energy q v := by
  have hc : (q v u).re = (q u v).re := by
    rw [hq v u]
    rfl
  simp only [SpatialVariational.energy, map_sub, map_smulₛₗ, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
    Complex.conj_ofReal, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hc]
  ring

/-- Subtracting a scalar energy preserves the same exact three-term expansion. -/
theorem hermitianForm_centered_energy_sub_real_smul
    (q : Spatial.Operators.AlgebraicForm E) (hq : ∀ u v, q u v = star (q v u))
    (u v : E) (c e : ℝ) :
    SpatialVariational.energy q (u - (c : ℂ) • v) - e * ‖u - (c : ℂ) • v‖ ^ 2 =
      (SpatialVariational.energy q u - e * ‖u‖ ^ 2) -
      2 * c * ((q u v).re - e * (inner ℂ u v).re) +
      c ^ 2 * (SpatialVariational.energy q v - e * ‖v‖ ^ 2) := by
  rw [hermitianForm_energy_sub_real_smul q hq]
  have hn : ‖u - (c : ℂ) • v‖ ^ 2 =
      ‖u‖ ^ 2 - 2 * c * (inner ℂ u v).re + c ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, inner_smul_right]
    have hcre : RCLike.re ((c : ℂ) * inner ℂ u v) = c * (inner ℂ u v).re := by
      change ((c : ℂ) * inner ℂ u v).re = _
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hcre]
    ring
  rw [hn]
  ring

end Spatial
