import StrongCoupling.Spatial.Energy.PhysicalVariationalInputs

/-! Homogeneity and normalization for the blueprint's variational values. -/
namespace SpatialVariational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The real diagonal has the quadratic complex homogeneity of the original form. -/
theorem energy_smul (q : Spatial.Operators.AlgebraicForm E) (c : ℂ) (u : E) :
    energy q (c • u) = ‖c‖ ^ 2 * energy q u := by
  simp only [energy, map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
  rw [← mul_assoc, Complex.mul_conj']
  simp [pow_two]

/-- Normalizing a nonzero vector gives its Rayleigh quotient. -/
theorem energy_normalize (q : Spatial.Operators.AlgebraicForm E) {u : E} (hu : u ≠ 0) :
    energy q (((‖u‖ : ℂ)⁻¹) • u) = energy q u / ‖u‖ ^ 2 := by
  rw [energy_smul]
  simp only [norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u)]
  ring

/-- Every nonzero vector in a finite trial space has Rayleigh quotient at
most that trial space's unit-energy supremum. -/
theorem rayleighQuotient_le_rayleighSup (q : Spatial.Operators.AlgebraicForm E)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] {u : V} (hu : u ≠ 0) :
    energy q (u : E) / ‖(u : E)‖ ^ 2 ≤ rayleighSup q V := by
  have huE : (u : E) ≠ 0 := by
    intro h
    exact hu (Subtype.ext h)
  let v : V := ((‖u‖ : ℂ)⁻¹) • u
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hu
  have h := energy_le_rayleighSup q V (u := v) hv
  change energy q (((‖(u : E)‖ : ℂ)⁻¹) • (u : E)) ≤ _ at h
  rwa [energy_normalize q huE] at h

end SpatialVariational
