import ExcitationUpperBound.Analysis.Spectral.CompactSpectralKernel
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! A complete eigenbasis for a compact self-adjoint operator, including its
kernel. No injectivity or infinite-rank hypothesis is required. The index
retains the exact eigenvalue, so whole degenerate eigenspaces can be selected.
-/

noncomputable section
set_option maxHeartbeats 800000
open scoped InnerProductSpace
open Module

namespace Spatial.Analysis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def compactResponseEigenspaceIndex (A : H →L[ℝ] H) (μ : ℝ) :
    Set (Module.End.eigenspace A.toLinearMap μ) :=
  Classical.choose (exists_hilbertBasis ℝ (Module.End.eigenspace A.toLinearMap μ))

def compactResponseEigenspaceBasis (A : H →L[ℝ] H) (μ : ℝ) :
    HilbertBasis (compactResponseEigenspaceIndex A μ) ℝ (Module.End.eigenspace A.toLinearMap μ) :=
  Classical.choose (Classical.choose_spec
    (exists_hilbertBasis ℝ (Module.End.eigenspace A.toLinearMap μ)))

def CompactResponseEigenbasisIndex (A : H →L[ℝ] H) :=
  Σ μ : ℝ, compactResponseEigenspaceIndex A μ

def compactResponseEigenfamily (A : H →L[ℝ] H) (i : CompactResponseEigenbasisIndex A) : H :=
  (compactResponseEigenspaceBasis A i.1 i.2).val

theorem compactResponseEigenfamily_eigenvector (A : H →L[ℝ] H)
    (i : CompactResponseEigenbasisIndex A) :
    A (compactResponseEigenfamily A i) = i.1 • compactResponseEigenfamily A i :=
  Module.End.mem_eigenspace_iff.mp (compactResponseEigenspaceBasis A i.1 i.2).property

theorem compactResponseEigenfamily_orthonormal (A : H →L[ℝ] H) (hA : A.IsSymmetric) :
    Orthonormal ℝ (compactResponseEigenfamily A) :=
  hA.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
    (fun μ => (compactResponseEigenspaceBasis A μ).orthonormal)

theorem compactResponseEigenfamily_total (A : H →L[ℝ] H)
    (hc : IsCompactOperator A) (hA : A.IsSymmetric) :
    (Submodule.span ℝ (Set.range (compactResponseEigenfamily A)))ᗮ = ⊥ := by
  apply le_antisymm
  · intro x hx
    have hxall : x ∈ (⨆ μ : ℝ, Module.End.eigenspace A.toLinearMap μ)ᗮ := by
      rw [← Submodule.iInf_orthogonal]
      simp only [Submodule.mem_iInf]
      intro μ
      apply (Submodule.mem_orthogonal' _ _).2
      intro y hy
      let S := Module.End.eigenspace A.toLinearMap μ
      have hlin : (innerSL ℝ x).comp S.subtypeL = 0 := by
        have hd : Dense (Submodule.span ℝ (Set.range (compactResponseEigenspaceBasis A μ)) : Set S) := by
          rw [Submodule.dense_iff_topologicalClosure_eq_top]
          exact (compactResponseEigenspaceBasis A μ).dense_span
        apply ContinuousLinearMap.ext_on hd
        rintro _ ⟨j,rfl⟩
        change inner ℝ x (compactResponseEigenfamily A ⟨μ,j⟩) = 0
        rw [real_inner_comm]
        have hmem : compactResponseEigenfamily A ⟨μ,j⟩ ∈
            Submodule.span ℝ (Set.range (compactResponseEigenfamily A)) :=
          Submodule.subset_span ⟨⟨μ,j⟩,rfl⟩
        exact (Submodule.mem_orthogonal
          (Submodule.span ℝ (Set.range (compactResponseEigenfamily A))) x).1 hx _ hmem
      exact congrArg (fun T : S →L[ℝ] ℝ => T ⟨y,hy⟩) hlin
    rw [A.orthogonalComplement_iSup_eigenspaces_eq_bot hc hA] at hxall
    exact hxall
  · exact bot_le

/-- The complete real response eigenbasis, including every kernel direction. -/
def compactResponseEigenbasis (A : H →L[ℝ] H) (hc : IsCompactOperator A) (hA : A.IsSymmetric) :
    HilbertBasis (CompactResponseEigenbasisIndex A) ℝ H :=
  HilbertBasis.mkOfOrthogonalEqBot (compactResponseEigenfamily_orthonormal A hA)
    (compactResponseEigenfamily_total A hc hA)

@[simp] theorem compactResponseEigenbasis_apply (A : H →L[ℝ] H)
    (hc : IsCompactOperator A) (hA : A.IsSymmetric) (i : CompactResponseEigenbasisIndex A) :
    compactResponseEigenbasis A hc hA i = compactResponseEigenfamily A i :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i

theorem compactResponseEigenbasis_eigenvector (A : H →L[ℝ] H)
    (hc : IsCompactOperator A) (hA : A.IsSymmetric) (i : CompactResponseEigenbasisIndex A) :
    A (compactResponseEigenbasis A hc hA i) = i.1 • compactResponseEigenbasis A hc hA i := by
  rw [compactResponseEigenbasis_apply]
  exact compactResponseEigenfamily_eigenvector A i

theorem compactResponseEigenbasis_eigenvalue_nonneg (A : H →L[ℝ] H)
    (hc : IsCompactOperator A) (hA : A.IsPositive) (i : CompactResponseEigenbasisIndex A) :
    0 ≤ i.1 := by
  have h := hA.re_inner_nonneg_right (compactResponseEigenbasis A hc hA.isSymmetric i)
  rw [compactResponseEigenbasis_eigenvector, inner_smul_right,
    real_inner_self_eq_norm_sq, (compactResponseEigenbasis A hc hA.isSymmetric).orthonormal.norm_eq_one] at h
  simpa using h

end Spatial.Analysis
