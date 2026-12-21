import ExcitationUpperBound.Pekar.Hessian.HessianFiniteColumnApproximation
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! Genuine operator-norm approximation by the literal finite projections,
and compactness obtained from the proved squared-column tails. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ContDiff
namespace Spatial.Analysis

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- The exact finite-projection tail controls the operator norm. -/
theorem norm_sub_hessianFiniteProjection_le
    (e : HilbertBasis ℕ ℂ Spatial.OnePhonon) (A : Spatial.OnePhonon →L[ℂ] K)
    (hs : Summable (fun j => ‖A (e j)‖ ^ 2)) (N : ℕ) :
    ‖A - A.comp (hessianFiniteProjection e N)‖ ≤
      Real.sqrt (∑' j, if N ≤ j then ‖A (e j)‖ ^ 2 else 0) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  have hb := norm_sub_hessianFiniteProjection_apply_sq_le e A hs N x
  have hr := Real.le_sqrt_of_sq_le hb
  rw [Real.sqrt_mul (sq_nonneg ‖x‖), Real.sqrt_sq (norm_nonneg x)] at hr
  change ‖A x - A (hessianFiniteProjection e N x)‖ ≤ _
  rw [← map_sub]
  exact hr.trans_eq (mul_comm _ _)

/-- The actual squared-column tail vanishes along the prescribed P_N. -/
lemma hessian_column_tail_tendsto_zero
    (e : HilbertBasis ℕ ℂ Spatial.OnePhonon) (A : Spatial.OnePhonon →L[ℂ] K) :
    Tendsto (fun N : ℕ => ∑' j, if N ≤ j then ‖A (e j)‖ ^ 2 else 0)
      atTop (𝓝 0) := by
  have ht := (tendsto_tsum_compl_atTop_zero (fun j : ℕ => ‖A (e j)‖ ^ 2)).comp
    tendsto_finset_range
  have he (N : ℕ) :
      (∑' j : {j : ℕ // j ∉ Finset.range N}, ‖A (e j)‖ ^ 2) =
        ∑' j, if N ≤ j then ‖A (e j)‖ ^ 2 else 0 := by
    calc
      _ = ∑' j, ({j : ℕ | j ∉ Finset.range N}).indicator
          (fun j => ‖A (e j)‖ ^ 2) j :=
        tsum_subtype {j : ℕ | j ∉ Finset.range N} (fun j => ‖A (e j)‖ ^ 2)
      _ = _ := by
        apply tsum_congr
        intro j
        simp only [Set.indicator_apply, Set.mem_setOf_eq, Finset.mem_range, not_lt]
  simpa only [Function.comp_def, he] using ht

/-- Finite-column operators converge in the original operator norm. -/
theorem hessianFiniteProjection_comp_tendsto
    (e : HilbertBasis ℕ ℂ Spatial.OnePhonon) (A : Spatial.OnePhonon →L[ℂ] K)
    (hs : Summable (fun j => ‖A (e j)‖ ^ 2)) :
    Tendsto (fun N => A.comp (hessianFiniteProjection e N)) atTop (𝓝 A) := by
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp
    (hessian_column_tail_tendsto_zero e A)
  have hn : Tendsto (fun N => ‖A - A.comp (hessianFiniteProjection e N)‖) atTop (𝓝 0) :=
    squeeze_zero (fun N => ContinuousLinearMap.opNorm_nonneg _)
      (fun N => norm_sub_hessianFiniteProjection_le e A hs N) (by simpa only [Function.comp_def, Real.sqrt_zero] using ht)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [norm_sub_rev] using hn

/-- The literal projection is compact: each summand factors through ℂ. -/
lemma isCompactOperator_hessianFiniteProjection
    (e : HilbertBasis ℕ ℂ Spatial.OnePhonon) (N : ℕ) :
    IsCompactOperator (hessianFiniteProjection e N) := by
  change hessianFiniteProjection e N ∈
    compactOperator (RingHom.id ℂ) Spatial.OnePhonon Spatial.OnePhonon
  unfold hessianFiniteProjection
  apply Submodule.sum_mem
  intro j hj
  change IsCompactOperator ((innerSL ℂ (e j)).smulRight (e j))
  have hc : IsCompactOperator (innerSL ℂ (e j)) :=
    isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (e j))
  exact hc.continuous_comp (continuous_id.smul continuous_const)

/-- Summable actual columns imply compactness by verified PN approximation. -/
theorem isCompactOperator_of_hessian_columns [CompleteSpace K]
    (e : HilbertBasis ℕ ℂ Spatial.OnePhonon) (A : Spatial.OnePhonon →L[ℂ] K)
    (hs : Summable (fun j => ‖A (e j)‖ ^ 2)) : IsCompactOperator A := by
  apply isCompactOperator_of_tendsto (hessianFiniteProjection_comp_tendsto e A hs)
  exact Eventually.of_forall (fun N =>
    (isCompactOperator_hessianFiniteProjection e N).clm_comp A)

/-- The original reduced-electron response is compact; no compactness of a
singular multiplier is assumed. -/
theorem isCompactOperator_hessianElectronResponse
    (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (ψ : Spatial.EuclideanSpace3 → ℂ)
    (h1 : Integrable ψ (volume : Measure Spatial.EuclideanSpace3))
    (h2 : MemLp ψ 2 (volume : Measure Spatial.EuclideanSpace3))
    (h3 : MemLp ψ 3 (volume : Measure Spatial.EuclideanSpace3))
    (e : HilbertBasis ℕ ℂ Spatial.OnePhonon) :
    IsCompactOperator (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3) := by
  obtain ⟨c, C, hc, hC, hco⟩ :=
    exists_pekarElectronForm_h1_equivalence u hmass henergy r hr hpos hu
  apply isCompactOperator_of_hessian_columns e
  exact hessianElectronResponse_h1_column_summable u hmass henergy r hr hpos hu
    ψ h1 h2 h3 c hc
    (fun h hh => (hco h ((mem_pekarElectronOrthogonal u h).mp hh)).1) e e.orthonormal

end Spatial.Analysis
