module

public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Compact self-adjoint operators with a kernel

The ultraviolet response operator need not be injective. The nonzero
eigenspaces therefore exhaust exactly the orthogonal complement of its kernel.
These statements apply to both real and complex Hilbert spaces and use the
compact spectral theorem already present in Mathlib.
-/

public section

open scoped InnerProductSpace
open Module

namespace Spatial

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The orthogonal complement of the nonzero eigenspaces is precisely the
kernel, even when the compact self-adjoint operator has finite rank. -/
theorem compactSelfAdjoint_nonzeroEigenspaces_orthogonal_eq_kernel
    (A : H →L[𝕜] H) (hc : IsCompactOperator A) (hs : A.IsSymmetric) :
    (⨆ μ : {r : 𝕜 // r ≠ 0}, Module.End.eigenspace A.toLinearMap μ.val)ᗮ =
      LinearMap.ker A.toLinearMap := by
  ext x
  constructor
  · intro hx
    have hAx : A x ∈ (⨆ μ : 𝕜, Module.End.eigenspace A.toLinearMap μ)ᗮ := by
      rw [← Submodule.iInf_orthogonal]
      simp only [Submodule.mem_iInf]
      intro μ
      apply (Submodule.mem_orthogonal _ _).mpr
      intro y hy
      have hye : A y = μ • y := (Module.End.mem_eigenspace_iff.mp hy)
      have hsym : ⟪A y, x⟫_𝕜 = ⟪y, A x⟫_𝕜 := hs y x
      rw [← hsym, hye, inner_smul_left]
      by_cases hμ : μ = 0
      · simp [hμ]
      · have hle : Module.End.eigenspace A.toLinearMap μ ≤
            ⨆ ν : {r : 𝕜 // r ≠ 0}, Module.End.eigenspace A.toLinearMap ν.val :=
          le_iSup_of_le ⟨μ, hμ⟩ le_rfl
        have hxμ : x ∈ (Module.End.eigenspace A.toLinearMap μ)ᗮ :=
          Submodule.orthogonal_le hle hx
        rw [(Submodule.mem_orthogonal _ _).mp hxμ y hy, mul_zero]
    rw [A.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs] at hAx
    exact hAx
  · intro hx
    rw [← Submodule.iInf_orthogonal]
    simp only [Submodule.mem_iInf]
    intro μ
    apply (Submodule.mem_orthogonal _ _).mpr
    intro y hy
    have hye : A y = μ.val • y := Module.End.mem_eigenspace_iff.mp hy
    have hsym : ⟪A y, x⟫_𝕜 = ⟪y, A x⟫_𝕜 := hs y x
    have hprod : (starRingEnd 𝕜) μ.val * ⟪y, x⟫_𝕜 = 0 := by
      rw [← inner_smul_left, ← hye, hsym, show A x = 0 from hx, inner_zero_right]
    have hconj : (starRingEnd 𝕜) μ.val ≠ 0 := by simpa using μ.property
    exact (mul_eq_zero.mp hprod).resolve_left hconj

/-- A compact positive operator on a real Hilbert space has no negative
eigenspace. This does not assume that the operator is injective. -/
theorem positiveOperator_eigenspace_eq_bot_of_neg
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (A : K →L[ℝ] K) (hA : A.IsPositive) {μ : ℝ} (hμ : μ < 0) :
    Module.End.eigenspace A.toLinearMap μ = ⊥ := by
  by_contra hne
  have hev : Module.End.HasEigenvalue A.toLinearMap μ :=
    Module.End.hasEigenvalue_iff.mpr hne
  exact (not_le_of_gt hμ) (eigenvalue_nonneg_of_nonneg hev hA.re_inner_nonneg_right)

/-- For a positive compact operator the positive eigenspaces have exactly
the original kernel as their orthogonal complement. -/
theorem positiveCompact_positiveEigenspaces_orthogonal_eq_kernel
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (A : K →L[ℝ] K) (hA : A.IsPositive) (hc : IsCompactOperator A) :
    (⨆ μ : {r : ℝ // 0 < r}, Module.End.eigenspace A.toLinearMap μ.val)ᗮ =
      LinearMap.ker A.toLinearMap := by
  have heq : (⨆ μ : {r : ℝ // r ≠ 0}, Module.End.eigenspace A.toLinearMap μ.val) =
      ⨆ μ : {r : ℝ // 0 < r}, Module.End.eigenspace A.toLinearMap μ.val := by
    apply le_antisymm
    · refine iSup_le fun μ => ?_
      by_cases hp : 0 < μ.val
      · exact le_iSup_of_le ⟨μ.val, hp⟩ le_rfl
      · have hn : μ.val < 0 := lt_of_le_of_ne (le_of_not_gt hp) μ.property
        rw [positiveOperator_eigenspace_eq_bot_of_neg A hA hn]
        exact bot_le
    · exact iSup_le fun μ => le_iSup_of_le ⟨μ.val, ne_of_gt μ.property⟩ le_rfl
  rw [← heq]
  exact compactSelfAdjoint_nonzeroEigenspaces_orthogonal_eq_kernel A hc hA.isSymmetric

/-- The nonzero spectral subspace is dense in the orthogonal complement
of the kernel. It need not be dense in the whole Hilbert space. -/
theorem compactSelfAdjoint_nonzeroEigenspaces_closure
    (A : H →L[𝕜] H) (hc : IsCompactOperator A) (hs : A.IsSymmetric) :
    (⨆ μ : {r : 𝕜 // r ≠ 0}, Module.End.eigenspace A.toLinearMap μ.val).topologicalClosure =
      (LinearMap.ker A.toLinearMap)ᗮ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure,
    compactSelfAdjoint_nonzeroEigenspaces_orthogonal_eq_kernel A hc hs]

end Spatial
