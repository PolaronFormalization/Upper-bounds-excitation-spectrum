import ExcitationUpperBound.Fock.Weyl.WeylNumberForms
import ExcitationUpperBound.Variational.HermitianEnergyDetermination

/-! Polarized Weyl displacement of the original number quadratic form. -/

noncomputable section
set_option autoImplicit false

namespace Spatial.Bosons

open scoped InnerProductSpace

private def numberGraphCrossForm
    (A B : PhononNumberFormGraph →L[ℂ] Spatial.Bosons.BosonicFockSpace) :
    Spatial.Operators.AlgebraicForm PhononNumberFormGraph :=
  ((innerₛₗ ℂ).comp A.toLinearMap).compl₂ B.toLinearMap

private theorem numberGraphCrossForm_apply
    (A B : PhononNumberFormGraph →L[ℂ] Spatial.Bosons.BosonicFockSpace)
    (u v : PhononNumberFormGraph) :
    numberGraphCrossForm A B u v = ⟪A u, B v⟫_ℂ := rfl

/-- Exact polarized number energy after a physical Weyl displacement. -/
theorem numberHalfExtended_pairing (g : Spatial.Bosons.OneBoson) (u v : PhononNumberFormGraph) :
    ⟪numberHalfExtended g u, numberHalfExtended g v⟫_ℂ =
      ⟪numberHalfMap u, numberHalfMap v⟫_ℂ +
      ⟪numberDomainEmbedding (1 / 2) (by norm_num) u, ordinaryAnnihilationHalfMap g v⟫_ℂ +
      ⟪ordinaryAnnihilationHalfMap g u, numberDomainEmbedding (1 / 2) (by norm_num) v⟫_ℂ +
      ((‖g‖ ^ 2 : ℝ) : ℂ) *
        ⟪numberDomainEmbedding (1 / 2) (by norm_num) u,
          numberDomainEmbedding (1 / 2) (by norm_num) v⟫_ℂ := by
  let i := numberDomainEmbedding (1 / 2) (by norm_num)
  let a := ordinaryAnnihilationHalfMap g
  let q := numberGraphCrossForm (numberHalfExtended g) (numberHalfExtended g)
  let r := numberGraphCrossForm numberHalfMap numberHalfMap +
    numberGraphCrossForm i a + numberGraphCrossForm a i +
      ((‖g‖ ^ 2 : ℝ) : ℂ) • numberGraphCrossForm i i
  have hq : ∀ x y, q x y = star (q y x) := by
    intro x y
    exact (inner_conj_symm (𝕜 := ℂ) (numberHalfExtended g x) (numberHalfExtended g y)).symm
  have hr : ∀ x y, r x y = star (r y x) := by
    intro x y
    simp only [r, LinearMap.add_apply, LinearMap.smul_apply, numberGraphCrossForm_apply,
      smul_eq_mul, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
      inner_conj_symm]
    abel
  have he : ∀ x, SpatialVariational.energy q x = SpatialVariational.energy r x := by
    intro x
    have hc : (⟪a x, i x⟫_ℂ).re = (⟪i x, a x⟫_ℂ).re := by
      have h := congrArg Complex.re (inner_conj_symm (a x) (i x))
      simpa only [Complex.conj_re] using h.symm
    simp only [SpatialVariational.energy, q, r, LinearMap.add_apply, LinearMap.smul_apply,
      numberGraphCrossForm_apply, smul_eq_mul, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hc]
    have h := numberHalfExtended_energy g x
    change ‖numberHalfExtended g x‖ ^ 2 = ‖numberHalfMap x‖ ^ 2 +
      2 * (⟪i x, a x⟫_ℂ).re + ‖g‖ ^ 2 * ‖i x‖ ^ 2 at h
    linarith
  have hqr := hermitianForm_eq_of_energy_eq q r hq hr he
  exact congrArg (fun Q : Spatial.Operators.AlgebraicForm PhononNumberFormGraph => Q u v) hqr

end Spatial.Bosons
