import StrongCoupling.Spatial.Occupation.FiniteModeQuadraticForm
import StrongCoupling.Spatial.Operators.Polarization

/-! The actual finite-mode sesquilinear form and the source polarization identity. -/

noncomputable section
open scoped InnerProductSpace

namespace Spatial.Bosons

variable {K : Type*} {M : ℕ}

/-- The source finite-mode form, using only the original continuous number
and ordinary field maps on the existing complete number graph. -/
def finiteModeQuadraticPairing (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (κ : Fin M → ℝ) : Spatial.Operators.AlgebraicForm PhononNumberFormGraph :=
  ((innerₛₗ ℂ).comp numberHalfMap.toLinearMap).compl₂ numberHalfMap.toLinearMap -
    (1 / 4 : ℂ) • ∑ i : Fin M, (κ i : ℂ) •
      (((innerₛₗ ℂ).comp (ordinaryFieldHalfMap (b (Sum.inl i))).toLinearMap).compl₂
        (ordinaryFieldHalfMap (b (Sum.inl i))).toLinearMap)

theorem finiteModeQuadraticPairing_apply (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (κ : Fin M → ℝ) (u v : PhononNumberFormGraph) :
    finiteModeQuadraticPairing b κ u v =
      inner ℂ (numberHalfMap u) (numberHalfMap v) - (1 / 4 : ℂ) *
        ∑ i : Fin M, (κ i : ℂ) *
          inner ℂ (ordinaryFieldHalfMap (b (Sum.inl i)) u) (ordinaryFieldHalfMap (b (Sum.inl i)) v) := by
  simp [finiteModeQuadraticPairing, Finset.sum_apply]

/-- Its diagonal is literally the previously verified physical quadratic energy. -/
theorem finiteModeQuadraticPairing_self (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (κ : Fin M → ℝ) (u : PhononNumberFormGraph) :
    finiteModeQuadraticPairing b κ u u = (finiteModeQuadraticEnergy b κ u : ℂ) := by
  rw [finiteModeQuadraticPairing_apply]
  simp only [inner_self_eq_norm_sq_to_K]
  unfold finiteModeQuadraticEnergy
  push_cast
  rfl

/-- The exact Hermitian source pairing. -/
theorem finiteModeQuadraticPairing_hermitian (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (κ : Fin M → ℝ) (u v : PhononNumberFormGraph) :
    finiteModeQuadraticPairing b κ u v = star (finiteModeQuadraticPairing b κ v u) := by
  have hc : (starRingEnd ℂ) (1 / 4 : ℂ) = (1 / 4 : ℂ) := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num]
    exact Complex.conj_ofReal _
  simp only [finiteModeQuadraticPairing_apply, ← starRingEnd_apply, map_sub, map_mul,
    map_sum, Complex.conj_ofReal, inner_conj_symm, hc]

/-- The source four-point polarization, with the convention linear in the second slot. -/
theorem finiteModeQuadraticPairing_polarization (b : HilbertBasis (Fin M ⊕ K) ℂ Spatial.Bosons.OneBoson)
    (κ : Fin M → ℝ) (u v : PhononNumberFormGraph) :
    finiteModeQuadraticPairing b κ u v =
      (finiteModeQuadraticPairing b κ (u + v) (u + v) -
        finiteModeQuadraticPairing b κ (u - v) (u - v) +
        Complex.I * finiteModeQuadraticPairing b κ (u - Complex.I • v) (u - Complex.I • v) -
        Complex.I * finiteModeQuadraticPairing b κ (u + Complex.I • v) (u + Complex.I • v)) / 4 := by
  simp only [map_add, map_sub, map_smulₛₗ, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq] <;> ring

end Spatial.Bosons
