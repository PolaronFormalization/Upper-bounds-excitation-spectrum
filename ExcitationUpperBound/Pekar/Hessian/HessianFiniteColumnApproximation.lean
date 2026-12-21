import ExcitationUpperBound.Pekar.Hessian.HessianResponseColumnSummability
import ExcitationUpperBound.Analysis.HilbertOrthonormalSeries
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The Hilbert-basis estimate needed for genuine finite-column operator
approximation. The estimate is derived from finite Cauchy--Schwarz and basis
reconstruction, rather than assumed as a Hilbert--Schmidt theorem. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology InnerProductSpace ContDiff
namespace HilbertBasis

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- Squared-summable actual columns bound the action on every vector. -/
theorem norm_apply_sq_le_tsum_columns (e : HilbertBasis ℕ ℂ H) (A : H →L[ℂ] K)
    (hs : Summable (fun j => ‖A (e j)‖ ^ 2)) (x : H) :
    ‖A x‖ ^ 2 ≤ ‖x‖ ^ 2 * ∑' j, ‖A (e j)‖ ^ 2 := by
  have hb (s : Finset ℕ) :
      ‖∑ j ∈ s, e.repr x j • A (e j)‖ ^ 2 ≤
        ‖x‖ ^ 2 * ∑' j, ‖A (e j)‖ ^ 2 := by
    have htri : ‖∑ j ∈ s, e.repr x j • A (e j)‖ ≤
        ∑ j ∈ s, ‖e.repr x j‖ * ‖A (e j)‖ := by
      calc
        _ ≤ ∑ j ∈ s, ‖e.repr x j • A (e j)‖ := norm_sum_le _ _
        _ = _ := by simp only [norm_smul]
    have hsq : ‖∑ j ∈ s, e.repr x j • A (e j)‖ ^ 2 ≤
        (∑ j ∈ s, ‖e.repr x j‖ * ‖A (e j)‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))).2 htri
    have hcs := sum_mul_sq_le_sq_mul_sq s
      (fun j => ‖e.repr x j‖) (fun j => ‖A (e j)‖)
    have hcoeff : ∑ j ∈ s, ‖e.repr x j‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      simpa only [HilbertBasis.repr_apply_apply] using
        (e.orthonormal.sum_inner_products_le (s := s) x)
    have hcol : ∑ j ∈ s, ‖A (e j)‖ ^ 2 ≤ ∑' j, ‖A (e j)‖ ^ 2 :=
      hs.sum_le_tsum s (fun j _ => sq_nonneg _)
    have hnon : 0 ≤ ∑ j ∈ s, ‖A (e j)‖ ^ 2 := sum_nonneg (fun j _ => sq_nonneg _)
    exact hsq.trans (hcs.trans (mul_le_mul hcoeff hcol hnon (sq_nonneg _)))
  have ht : Tendsto (fun n : ℕ => ∑ j ∈ range n, e.repr x j • A (e j)) atTop (𝓝 (A x)) := by
    have hm := (A.continuous.tendsto x).comp (e.hasSum_repr x).tendsto_sum_nat
    simpa only [Function.comp_def, map_sum, map_smul] using hm
  exact le_of_tendsto ((continuous_norm.tendsto (A x)).pow 2 |>.comp ht)
    (Eventually.of_forall (fun n => hb (range n)))

end HilbertBasis

namespace Spatial.Analysis

/-- The literal projection onto the first N vectors of an actual Hilbert basis. -/
def hessianFiniteProjection (e : HilbertBasis ℕ ℂ Spatial.OnePhonon) (N : ℕ) :
    Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  ∑ j ∈ Finset.range N, (innerSL ℂ (e j)).smulRight (e j)

lemma hessianFiniteProjection_apply (e : HilbertBasis ℕ ℂ Spatial.OnePhonon)
    (N : ℕ) (x : Spatial.OnePhonon) :
    hessianFiniteProjection e N x = ∑ j ∈ Finset.range N, e.repr x j • e j := by
  simp only [hessianFiniteProjection, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, HilbertBasis.repr_apply_apply]

lemma hessianFiniteProjection_basis (e : HilbertBasis ℕ ℂ Spatial.OnePhonon)
    (N j : ℕ) : hessianFiniteProjection e N (e j) = if j < N then e j else 0 := by
  classical
  rw [hessianFiniteProjection_apply]
  simp only [HilbertBasis.repr_apply_apply, orthonormal_iff_ite.mp e.orthonormal]
  simp [Finset.sum_ite_eq', Finset.mem_range]

/-- The genuine PN-tail estimate for every bounded operator with summable
squared basis columns, without any assumed compactness. -/
theorem norm_sub_hessianFiniteProjection_apply_sq_le
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (e : HilbertBasis ℕ ℂ Spatial.OnePhonon) (A : Spatial.OnePhonon →L[ℂ] K)
    (hs : Summable (fun j => ‖A (e j)‖ ^ 2)) (N : ℕ) (x : Spatial.OnePhonon) :
    ‖A (x - hessianFiniteProjection e N x)‖ ^ 2 ≤
      ‖x‖ ^ 2 * ∑' j, if N ≤ j then ‖A (e j)‖ ^ 2 else 0 := by
  let D := A.comp (ContinuousLinearMap.id ℂ Spatial.OnePhonon - hessianFiniteProjection e N)
  have hd (j : ℕ) : ‖D (e j)‖ ^ 2 = if N ≤ j then ‖A (e j)‖ ^ 2 else 0 := by
    change ‖A (e j - hessianFiniteProjection e N (e j))‖ ^ 2 = _
    rw [hessianFiniteProjection_basis]
    by_cases hj : j < N
    · simp [hj, Nat.not_le.mpr hj]
    · simp [hj, Nat.le_of_not_gt hj]
  have hdom (j : ℕ) : ‖D (e j)‖ ^ 2 ≤ ‖A (e j)‖ ^ 2 := by
    rw [hd]
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have hD : Summable (fun j => ‖D (e j)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg _) hdom hs
  have hb := e.norm_apply_sq_le_tsum_columns D hD x
  simp_rw [hd] at hb
  simpa only [D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply] using hb

/-- Applied to the actual electron response, the PN tail is controlled by
its verified summable original-H¹ columns. -/
theorem hessianElectronResponse_projection_tail
    (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (ψ : Spatial.EuclideanSpace3 → ℂ)
    (h1 : Integrable ψ (volume : Measure Spatial.EuclideanSpace3))
    (h2 : MemLp ψ 2 (volume : Measure Spatial.EuclideanSpace3))
    (h3 : MemLp ψ 3 (volume : Measure Spatial.EuclideanSpace3))
    (c : ℝ) (hc : 0 < c)
    (hco : ∀ h : SobolevWeakSpace 1, h ∈ pekarElectronOrthogonal u →
      c * ‖h‖ ^ 2 ≤ pekarElectronForm u h)
    (e : HilbertBasis ℕ ℂ Spatial.OnePhonon) (N : ℕ) (x : Spatial.OnePhonon) :
    ‖hessianElectronResponse u hmass henergy r hr hpos hu ψ h3
      (x - hessianFiniteProjection e N x)‖ ^ 2 ≤
      ‖x‖ ^ 2 * ∑' j, if N ≤ j then
        ‖hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (e j)‖ ^ 2 else 0 := by
  exact norm_sub_hessianFiniteProjection_apply_sq_le e _
    (hessianElectronResponse_h1_column_summable u hmass henergy r hr hpos hu
      ψ h1 h2 h3 c hc hco e e.orthonormal) N x

end Spatial.Analysis
