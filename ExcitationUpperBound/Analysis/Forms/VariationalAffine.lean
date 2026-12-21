import StrongCoupling.Spatial.Energy.PhysicalVariationalInputs
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Positive affine changes of variational values

The affine portion of blueprint `lem:bp-minmax-transport`
(`VariationalOrderAndTransport`). The affine form is an actual algebraic
sesquilinear form built from the given form and the Hilbert inner product.
-/

open Set Metric
open scoped InnerProductSpace

namespace SpatialVariational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The form with quadratic energy `a * q[u] + c * ‖u‖²`. Explicit complex
real embeddings keep the coefficients in the existing form's scalar field. -/
noncomputable def affineForm (q : Spatial.Operators.AlgebraicForm E) (a c : ℝ) :
    Spatial.Operators.AlgebraicForm E :=
  Complex.ofReal a • q + Complex.ofReal c • innerₛₗ ℂ

theorem affineForm_apply (q : Spatial.Operators.AlgebraicForm E) (a c : ℝ) (u v : E) :
    affineForm q a c u v = Complex.ofReal a * q u v + Complex.ofReal c * ⟪u, v⟫_ℂ := rfl

theorem energy_affineForm (q : Spatial.Operators.AlgebraicForm E) (a c : ℝ) (u : E) :
    energy (affineForm q a c) u = a * energy q u + c * ‖u‖ ^ 2 := by
  rw [energy, affineForm_apply, inner_self_eq_norm_sq_to_K]
  simp [energy, pow_two]

theorem lower_bound_affineForm (q : Spatial.Operators.AlgebraicForm E)
    {b a : ℝ} (hb : ∀ u, b * ‖u‖ ^ 2 ≤ energy q u) (ha : 0 ≤ a) (c : ℝ) (u : E) :
    (a * b + c) * ‖u‖ ^ 2 ≤ energy (affineForm q a c) u := by
  rw [energy_affineForm]
  nlinarith [mul_le_mul_of_nonneg_left (hb u) ha]

theorem unitEnergySet_affineForm (q : Spatial.Operators.AlgebraicForm E)
    (a c : ℝ) (V : Submodule ℂ E) :
    unitEnergySet (affineForm q a c) V = (fun r : ℝ => a * r + c) '' unitEnergySet q V := by
  unfold unitEnergySet
  rw [Set.image_image]
  apply Set.image_congr
  intro u hu
  have hnorm : ‖(u : E)‖ = 1 := by
    simpa only [Submodule.norm_coe, mem_sphere_iff_norm, sub_zero] using hu
  simp only [Function.comp_apply, energy_affineForm, hnorm, one_pow, mul_one]

/-- Positive affine changes commute with the supremum over a nonempty
finite-dimensional unit sphere. -/
theorem rayleighSup_affineForm (q : Spatial.Operators.AlgebraicForm E)
    {a : ℝ} (ha : 0 < a) (c : ℝ) (V : Submodule ℂ E)
    [FiniteDimensional ℂ V] [Nontrivial V] :
    rayleighSup (affineForm q a c) V = a * rayleighSup q V + c := by
  let e : ℝ ≃o ℝ := (OrderIso.mulLeft₀ a ha).trans (OrderIso.addRight c)
  unfold rayleighSup
  rw [unitEnergySet_affineForm]
  exact (e.map_csSup' (unitEnergySet_nonempty q V) (unitEnergySet_bddAbove q V)).symm

/-- Positive affine changes commute with the nth min-max value. The source
form's lower bound and the existence of a trial space establish the real
conditional infimum before the order isomorphism is applied. -/
theorem minmaxValue_affineForm (q : Spatial.Operators.AlgebraicForm E)
    {a : ℝ} (ha : 0 < a) (c : ℝ) {b : ℝ}
    (hb : ∀ u, b * ‖u‖ ^ 2 ≤ energy q u) {n : ℕ} (hn : 0 < n)
    (htrial : (trialSubspaces (E := E) n).Nonempty) :
    minmaxValue (affineForm q a c) n = a * minmaxValue q n + c := by
  let e : ℝ ≃o ℝ := (OrderIso.mulLeft₀ a ha).trans (OrderIso.addRight c)
  have hset : rayleighSup (affineForm q a c) '' trialSubspaces (E := E) n =
      e '' (rayleighSup q '' trialSubspaces (E := E) n) := by
    rw [Set.image_image]
    apply Set.image_congr
    intro V hV
    letI : FiniteDimensional ℂ V := hV.1
    letI : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hV.2]; exact hn)
    exact rayleighSup_affineForm q ha c V
  unfold minmaxValue
  rw [hset]
  exact (e.map_csInf' (htrial.image _) (rayleighSup_values_bddBelow q hb hn)).symm

end SpatialVariational
