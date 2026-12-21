import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-! The dimension obstruction used in the lower bound of
`lem:bp-diagonal-minmax`: imposing fewer than `n` linear coordinate constraints
on an `n`-dimensional trial space leaves a nonzero vector. This module does
not assert a diagonal-form estimate or a variational-level identity. -/

namespace LinearMap

/-- A linear map into a space of smaller finite dimension has a nonzero null vector. -/
theorem exists_ne_zero_map_eq_zero_of_finrank_lt
    {K E F : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K E] [FiniteDimensional K F]
    (T : E →ₗ[K] F) (h : Module.finrank K F < Module.finrank K E) :
    ∃ v : E, v ≠ 0 ∧ T v = 0 := by
  obtain ⟨v, hvker, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T) h)
  exact ⟨v, hv, LinearMap.mem_ker.mp hvker⟩

/-- The complex null vector can be normalized in its existing ambient norm. -/
theorem exists_norm_eq_one_map_eq_zero_of_finrank_lt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (T : E →ₗ[ℂ] F) (h : Module.finrank ℂ F < Module.finrank ℂ E) :
    ∃ v : E, ‖v‖ = 1 ∧ T v = 0 := by
  obtain ⟨v, hv, hTv⟩ := T.exists_ne_zero_map_eq_zero_of_finrank_lt h
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  · rw [T.map_smul, hTv, smul_zero]

/-- Exactly the first `n - 1` coordinate constraints in the diagonal min-max proof. -/
theorem exists_ne_zero_first_coordinates_eq_zero
    {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {n : ℕ} (hn : 1 ≤ n) (hdim : Module.finrank ℂ E = n)
    (T : E →ₗ[ℂ] (Fin (n - 1) → ℂ)) :
    ∃ v : E, v ≠ 0 ∧ T v = 0 := by
  apply T.exists_ne_zero_map_eq_zero_of_finrank_lt
  rw [Module.finrank_fin_fun, hdim]
  exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_one hn) Nat.zero_lt_one

/-- The normalized witness belongs to the actual trial submodule, with its
inherited norm; no replacement trial-space carrier is introduced. -/
theorem exists_unit_first_coordinates_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] {n : ℕ}
    (hn : 1 ≤ n) (hdim : Module.finrank ℂ V = n)
    (T : V →ₗ[ℂ] (Fin (n - 1) → ℂ)) :
    ∃ v : V, ‖v‖ = 1 ∧ T v = 0 := by
  apply T.exists_norm_eq_one_map_eq_zero_of_finrank_lt
  rw [Module.finrank_fin_fun, hdim]
  exact Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_one hn) Nat.zero_lt_one

end LinearMap
