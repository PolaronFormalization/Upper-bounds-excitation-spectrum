module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Bounded positive square roots

These are the bounded-operator foundations for the reduced electron inverse.
The square root is the existing Mathlib continuous-functional-calculus square
root. No unbounded spectral calculus or additional spectral hypothesis is used.
-/

public section

open scoped InnerProductSpace

namespace Spatial

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- The bounded positive square root. The useful square identity assumes
positivity of the original operator. -/
noncomputable def positiveOperatorSquareRoot (R : H →L[ℂ] H) : H →L[ℂ] H :=
  CFC.sqrt R

theorem positiveOperatorSquareRoot_isPositive (R : H →L[ℂ] H) :
    (positiveOperatorSquareRoot R).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg R)

theorem positiveOperatorSquareRoot_comp_self (R : H →L[ℂ] H) (hR : R.IsPositive) :
    (positiveOperatorSquareRoot R).comp (positiveOperatorSquareRoot R) = R :=
  CFC.sqrt_mul_sqrt_self R (ContinuousLinearMap.nonneg_iff_isPositive.mpr hR)

theorem positiveOperatorSquareRoot_apply_twice (R : H →L[ℂ] H) (hR : R.IsPositive)
    (x : H) : positiveOperatorSquareRoot R (positiveOperatorSquareRoot R x) = R x :=
  DFunLike.congr_fun (positiveOperatorSquareRoot_comp_self R hR) x

theorem positiveOperatorSquareRoot_unique (R S : H →L[ℂ] H)
    (hS : S.IsPositive) (hSq : S.comp S = R) :
    positiveOperatorSquareRoot R = S :=
  CFC.sqrt_unique hSq (ContinuousLinearMap.nonneg_iff_isPositive.mpr hS)

/-- The square-root norm is the positive quadratic form of the original map. -/
theorem positiveOperatorSquareRoot_norm_sq (R : H →L[ℂ] H) (hR : R.IsPositive)
    (x : H) : ‖positiveOperatorSquareRoot R x‖ ^ 2 = (⟪x, R x⟫_ℂ).re := by
  have hs := (positiveOperatorSquareRoot_isPositive R).isSymmetric
  calc
    ‖positiveOperatorSquareRoot R x‖ ^ 2 =
        (⟪positiveOperatorSquareRoot R x, positiveOperatorSquareRoot R x⟫_ℂ).re :=
      by simpa only [RCLike.re_to_complex] using
        (inner_self_eq_norm_sq (𝕜 := ℂ) (positiveOperatorSquareRoot R x)).symm
    _ = (⟪x, positiveOperatorSquareRoot R (positiveOperatorSquareRoot R x)⟫_ℂ).re :=
      congrArg Complex.re (hs x (positiveOperatorSquareRoot R x))
    _ = (⟪x, R x⟫_ℂ).re := by rw [positiveOperatorSquareRoot_apply_twice R hR]

/-- The original positive operator and its positive square root have the same
kernel; a null space is never discarded. -/
theorem positiveOperatorSquareRoot_apply_eq_zero_iff (R : H →L[ℂ] H)
    (hR : R.IsPositive) (x : H) : positiveOperatorSquareRoot R x = 0 ↔ R x = 0 := by
  constructor
  · intro hx
    rw [← positiveOperatorSquareRoot_apply_twice R hR x, hx, map_zero]
  · intro hx
    have hn := positiveOperatorSquareRoot_norm_sq R hR x
    rw [hx, inner_zero_right, Complex.zero_re] at hn
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

/-- The identity used to lift the square root of an energy-space inclusion
product into the energy Hilbert space. -/
theorem positiveOperatorSquareRoot_norm_eq_adjoint_norm
    (J : E →L[ℂ] H) (R : H →L[ℂ] H) (hR : R.IsPositive)
    (hRJ : R = J.comp J.adjoint) (x : H) :
    ‖positiveOperatorSquareRoot R x‖ = ‖J.adjoint x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [positiveOperatorSquareRoot_norm_sq R hR,
    J.adjoint.apply_norm_sq_eq_inner_adjoint_right]
  simp only [ContinuousLinearMap.adjoint_adjoint, hRJ, RCLike.re_to_complex]

/-- A square root of an inclusion product has an actual contraction lift to
the source Hilbert space. For the reduced inverse, the source is the electron
energy space, so this supplies the form-domain lift used in derivative bounds.
The construction remains valid when the inclusion or its adjoint has a kernel. -/
theorem positiveOperatorSquareRoot_exists_contraction_lift
    (J : E →L[ℂ] H) (R : H →L[ℂ] H) (hR : R.IsPositive)
    (hRJ : R = J.comp J.adjoint) :
    ∃ U : H →L[ℂ] E, ‖U‖ ≤ 1 ∧ J.comp U = positiveOperatorSquareRoot R := by
  let S := positiveOperatorSquareRoot R
  let M : Submodule ℂ H := S.range.topologicalClosure
  let e : H →ₗ[ℂ] M := S.toLinearMap.codRestrict M
    (fun x => S.range.le_topologicalClosure (LinearMap.mem_range_self S.toLinearMap x))
  have hd : DenseRange e := by
    rw [DenseRange, Subtype.dense_iff]
    change closure (Set.range S) ⊆ closure (Subtype.val '' Set.range e)
    rw [← Set.range_comp]
    exact Set.Subset.refl _
  have hn : ∀ x, ‖J.adjoint.toLinearMap x‖ = ‖e x‖ := by
    intro x
    exact (positiveOperatorSquareRoot_norm_eq_adjoint_norm J R hR hRJ x).symm
  let V : M →ₗᵢ[ℂ] E := J.adjoint.toLinearMap.extendOfIsometry hd hn
  have hVe (x : H) : V (e x) = J.adjoint x :=
    J.adjoint.toLinearMap.extendOfIsometry_eq hd hn x
  have hJV : J.comp V.toContinuousLinearMap = S.comp M.subtypeL := by
    ext x
    refine hd.induction (P := fun z : M => J (V z) = S z.val) ?_ ?_ x
    · rintro _ ⟨y, rfl⟩
      change J (V (e y)) = S (S y)
      rw [hVe, show S (S y) = R y from positiveOperatorSquareRoot_apply_twice R hR y]
      exact (DFunLike.congr_fun hRJ y).symm
    · exact isClosed_eq (by fun_prop) (by fun_prop)
  let U : H →L[ℂ] E := V.toContinuousLinearMap.comp M.orthogonalProjectionOnto
  have hU : ‖U‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖V (M.orthogonalProjectionOnto x)‖ ≤ 1 * ‖x‖
    rw [V.norm_map, one_mul]
    exact M.norm_orthogonalProjectionOnto_apply_le x
  refine ⟨U, hU, ?_⟩
  have hSa : S.adjoint = S := (positiveOperatorSquareRoot_isPositive R).isSelfAdjoint
  have hM : Mᗮ = S.ker := by
    dsimp only [M]
    rw [Submodule.orthogonal_closure, S.orthogonal_range, hSa]
  have hSP (x : H) : S (M.starProjection x) = S x := by
    have hx := M.sub_starProjection_mem_orthogonal x
    rw [hM] at hx
    have hz : S (x - M.starProjection x) = 0 := hx
    rw [map_sub] at hz
    exact (sub_eq_zero.mp hz).symm
  ext x
  change (J.comp V.toContinuousLinearMap) (M.orthogonalProjectionOnto x) = S x
  rw [hJV]
  exact hSP x

end Spatial
