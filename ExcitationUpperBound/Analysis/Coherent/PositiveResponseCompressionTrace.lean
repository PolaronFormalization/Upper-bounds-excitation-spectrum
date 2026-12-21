import ExcitationUpperBound.Analysis.CompactResponseEigenbasis
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Finite trace bounds for a positive response under bounded compression.
The proof uses only the existing eigenbasis expansion and Bessel inequality. -/

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {I J : Type*}

theorem responseEigenbasis_hasSum_quadratic (b : HilbertBasis I ℝ H)
    (A : H →L[ℝ] H) (hA : A.IsSymmetric) (d : I → ℝ)
    (hd : ∀ i, A (b i) = d i • b i) (x : H) :
    HasSum (fun i => d i * ⟪b i,x⟫_ℝ ^ 2) ⟪x,A x⟫_ℝ := by
  convert b.hasSum_inner_mul_inner x (A x) using 1
  ext i
  have hs : ⟪A (b i),x⟫_ℝ = ⟪b i,A x⟫_ℝ := hA _ _
  rw [← hs, hd, inner_smul_left, real_inner_comm x]
  simp only [conj_trivial]
  ring

/-- A contraction on the input cannot increase the finite positive trace. -/
theorem positiveResponseCompression_finite_trace_bound (b : HilbertBasis I ℝ H)
    (A : H →L[ℝ] H) (hA : A.IsSymmetric) (d : I → ℝ)
    (hd : ∀ i, A (b i) = d i • b i) (hd0 : ∀ i, 0 ≤ d i) (hds : Summable d)
    (B : H →L[ℝ] H) (hB : ‖B‖ ≤ 1) (u : J → H) (hu : Orthonormal ℝ u)
    (s : Finset J) :
    (∑ j ∈ s, ⟪B (u j), A (B (u j))⟫_ℝ) ≤ ∑' i, d i := by
  classical
  have hs : HasSum (fun i => ∑ j ∈ s, d i * ⟪b i,B (u j)⟫_ℝ ^ 2)
      (∑ j ∈ s, ⟪B (u j),A (B (u j))⟫_ℝ) :=
    hasSum_sum (fun j _ => responseEigenbasis_hasSum_quadratic b A hA d hd (B (u j)))
  apply hasSum_le _ hs hds.hasSum
  intro i
  rw [← Finset.mul_sum]
  have hinner (j : J) : ⟪b i,B (u j)⟫_ℝ = ⟪u j,B.adjoint (b i)⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  simp_rw [hinner]
  have hb := hu.sum_inner_products_le (s := s) (B.adjoint (b i))
  simp only [Real.norm_eq_abs, sq_abs] at hb
  have hn : ‖B.adjoint (b i)‖ ≤ 1 := by
    calc
      _ ≤ ‖B.adjoint‖ * ‖b i‖ := B.adjoint.le_opNorm _
      _ = ‖B‖ := by rw [ContinuousLinearMap.adjoint.norm_map, b.orthonormal.norm_eq_one, mul_one]
      _ ≤ 1 := hB
  have hsq : ‖B.adjoint (b i)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (B.adjoint (b i))]
  exact (mul_le_mul_of_nonneg_left (hb.trans hsq) (hd0 i)).trans_eq (mul_one _)

/-- The same bound applies to any orthonormal family of compressed eigenvectors,
without choosing a countable enumeration or discarding a kernel. -/
theorem responseCompression_eigenvalues_summable (b : HilbertBasis I ℝ H)
    (A : H →L[ℝ] H) (hA : A.IsSymmetric) (d : I → ℝ)
    (hd : ∀ i, A (b i) = d i • b i) (hd0 : ∀ i, 0 ≤ d i) (hds : Summable d)
    (B : H →L[ℝ] H) (hB : ‖B‖ ≤ 1) (u : J → H) (hu : Orthonormal ℝ u)
    (e : J → ℝ) (he0 : ∀ j, 0 ≤ e j)
    (he : ∀ j, ⟪B (u j),A (B (u j))⟫_ℝ = e j) :
    Summable e ∧ (∑' j, e j) ≤ ∑' i, d i := by
  have hfin (s : Finset J) : (∑ j ∈ s, e j) ≤ ∑' i, d i := by
    simpa only [he] using positiveResponseCompression_finite_trace_bound
      b A hA d hd hd0 hds B hB u hu s
  exact ⟨summable_of_sum_le he0 hfin, Real.tsum_le_of_sum_le he0 hfin⟩

end Spatial.Analysis
