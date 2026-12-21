import StrongCoupling.Spatial.Energy.PhysicalVariationalInputs

/-! Hermitian sesquilinear forms are determined by their real energies. -/

namespace Spatial

open Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem hermitianForm_eq_of_energy_eq (q r : Spatial.Operators.AlgebraicForm E)
    (hq : ∀ u v, q u v = star (q v u))
    (hr : ∀ u v, r u v = star (r v u))
    (he : ∀ u, SpatialVariational.energy q u = SpatialVariational.energy r u) : q = r := by
  have hs : ∀ u v, (q - r) u v = star ((q - r) v u) := by
    intro u v
    simp only [LinearMap.sub_apply, star_sub, hq u v, hr u v]
  have hd : ∀ u, (q - r) u u = 0 := by
    intro u
    change q u u - r u u = 0
    rw [SpatialVariational.hermitian_diagonal_eq_ofReal_energy q hq,
      SpatialVariational.hermitian_diagonal_eq_ofReal_energy r hr, he, sub_self]
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have h := hermitian_mixed_bound (q - r) hs (show (0 : ℝ) ≤ 0 from le_rfl)
    (fun w => by rw [hd w]; simp) u v
  simpa only [LinearMap.sub_apply, zero_mul] using h

end Spatial
