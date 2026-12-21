import StrongCoupling.Spatial.Energy.PhysicalVariationalInputs

/-! Order properties of the blueprint's finite real min-max construction.
This is the order portion of `VariationalOrderAndTransport`.
-/
namespace SpatialVariational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A bound on the whole unit sphere bounds the Rayleigh supremum. -/
theorem rayleighSup_le_of_unit_bound (q : Spatial.Operators.AlgebraicForm E)
    (V : Submodule ℂ E) [Nontrivial V] {M : ℝ}
    (h : ∀ u : V, ‖u‖ = 1 → energy q (u : E) ≤ M) : rayleighSup q V ≤ M := by
  apply csSup_le (unitEnergySet_nonempty q V)
  rintro _ ⟨u, hu, rfl⟩
  apply h u
  simpa only [mem_sphere_iff_norm, sub_zero] using hu

/-- Pointwise form order preserves each finite-dimensional Rayleigh supremum. -/
theorem rayleighSup_mono {q₁ q₂ : Spatial.Operators.AlgebraicForm E}
    (h : ∀ u, energy q₁ u ≤ energy q₂ u)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] [Nontrivial V] :
    rayleighSup q₁ V ≤ rayleighSup q₂ V := by
  apply rayleighSup_le_of_unit_bound q₁ V
  intro u hu
  exact (h (u : E)).trans (energy_le_rayleighSup q₂ V hu)

/-- Form order preserves the nth variational value on the same domain. -/
theorem minmaxValue_mono {q₁ q₂ : Spatial.Operators.AlgebraicForm E}
    {b : ℝ} (hb : ∀ u, b * ‖u‖ ^ 2 ≤ energy q₁ u)
    {n : ℕ} (hn : 0 < n) (htrial : (trialSubspaces (E := E) n).Nonempty)
    (h : ∀ u, energy q₁ u ≤ energy q₂ u) : minmaxValue q₁ n ≤ minmaxValue q₂ n := by
  apply le_csInf (htrial.image _)
  rintro _ ⟨V, hV, rfl⟩
  letI : FiniteDimensional ℂ V := hV.1
  letI : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hV.2]; exact hn)
  exact (minmaxValue_le_rayleighSup q₁ hb hn hV).trans (rayleighSup_mono h V)


end SpatialVariational
