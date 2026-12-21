import ExcitationUpperBound.Trial.Residual.ResidualReconstruction
import StrongCoupling.Spatial.Analysis.L2Quotient
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! The L² coordinate isometry required in each of the four residual electron
Sobolev graph components. The Hilbert sum is the existing mathlib construction. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators Topology ENNReal
namespace Spatial.Analysis
variable {I R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

def residualElectronBasisLift (e : R) :
    Spatial.OnePhonon →L[ℂ] Lp R 2 (volume : Measure Spatial.EuclideanSpace3) :=
  ((1 : ℂ →L[ℂ] ℂ).smulRight e).compLpL 2 volume

theorem residualElectronBasisLift_ae (e : R) (u : Spatial.OnePhonon) :
    residualElectronBasisLift e u =ᵐ[volume] fun x => u x • e :=
  ((1 : ℂ →L[ℂ] ℂ).smulRight e).coeFn_compLpL u

theorem residualElectronBasisLift_inner (e f : R) (u v : Spatial.OnePhonon) :
    ⟪residualElectronBasisLift e u,residualElectronBasisLift f v⟫_ℂ =
      ⟪e,f⟫_ℂ * ⟪u,v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [residualElectronBasisLift_ae e u,residualElectronBasisLift_ae f v] with x hu hv
  rw [hu,hv,inner_smul_left,inner_smul_right]
  simp only [RCLike.inner_apply,Complex.star_def]
  ring

def residualElectronBasisIsometry (e : R) (he : ‖e‖=1) :
    Spatial.OnePhonon →ₗᵢ[ℂ] Lp R 2 (volume : Measure Spatial.EuclideanSpace3) where
  toLinearMap := (residualElectronBasisLift e).toLinearMap
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg u)).mp
    change ‖residualElectronBasisLift e u‖^2 = ‖u‖^2
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),
      RCLike.re_eq_complex_re,residualElectronBasisLift_inner]
    have hee : ⟪e,e⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K,he]
      norm_num
    rw [hee,one_mul]

theorem residualElectronBasisIsometry_orthogonal {e : I → R} (he : Orthonormal ℂ e) :
    OrthogonalFamily ℂ (fun _ : I => Spatial.OnePhonon)
      (fun j => residualElectronBasisIsometry (e j) (he.norm_eq_one j)) := by
  intro i j hij u v
  change ⟪residualElectronBasisLift (e i) u,residualElectronBasisLift (e j) v⟫_ℂ=0
  rw [residualElectronBasisLift_inner,he.inner_eq_zero hij,zero_mul]

/-- No new completion is used: this is mathlib's orthogonal Hilbert-sum isometry. -/
def residualElectronCoordinateIsometry {e : I → R} (he : Orthonormal ℂ e) :
    lp (fun _ : I => Spatial.OnePhonon) 2 →ₗᵢ[ℂ]
      Lp R 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (residualElectronBasisIsometry_orthogonal he).linearIsometry

theorem residualElectronCoordinateIsometry_hasSum {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => Spatial.OnePhonon) 2) :
    HasSum (fun j => residualElectronBasisLift (e j) (u j))
      (residualElectronCoordinateIsometry he u) :=
  (residualElectronBasisIsometry_orthogonal he).hasSum_linearIsometry u

private def residualElectronVectorLift (u : Spatial.OnePhonon) :
    R →L[ℂ] Lp R 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (ContinuousLinearMap.compLpL₂ 2 volume
    ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] R →L[ℂ] R).flip)).flip u

private theorem residualElectronVectorLift_apply (u : Spatial.OnePhonon) (r : R) :
    residualElectronVectorLift u r = residualElectronBasisLift r u := rfl

/-- A complete residual basis gives all physical Bochner L² vectors, not a
proper coordinate subspace. Density uses only constant indicators and the basis. -/
theorem residualElectronCoordinateIsometry_surjective (b : HilbertBasis I ℂ R) :
    Function.Surjective (residualElectronCoordinateIsometry b.orthonormal) := by
  classical
  let T := residualElectronCoordinateIsometry b.orthonormal
  let C := LinearMap.range T.toLinearMap
  have hC : IsClosed (C : Set (Lp R 2 (volume : Measure Spatial.EuclideanSpace3))) :=
    T.isometry.isUniformInducing.isComplete_range.isClosed
  have hlift (u : Spatial.OnePhonon) (r : R) : residualElectronBasisLift r u ∈ C := by
    let L : R →L[ℂ] Lp R 2 (volume : Measure Spatial.EuclideanSpace3) := residualElectronVectorLift u
    let W := C.comap L.toLinearMap
    have hW : IsClosed (W : Set R) := hC.preimage L.continuous
    have hs : Submodule.span ℂ (Set.range b) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change L (b j) ∈ C
      rw [residualElectronVectorLift_apply]
      refine ⟨lp.single 2 j u, ?_⟩
      exact (residualElectronBasisIsometry_orthogonal b.orthonormal).linearIsometry_apply_single u
    have ht := (Submodule.span ℂ (Set.range b)).topologicalClosure_minimal hs hW
    rw [b.dense_span] at ht
    have hr : r ∈ W := ht Submodule.mem_top
    exact hr
  intro U
  change U ∈ C
  refine Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (fun V => V ∈ C) ?_ ?_ hC U
  · intro r s hs hfinite
    rw [Lp.simpleFunc.coe_indicatorConst]
    have heq : indicatorConstLp 2 hs hfinite.ne r =
        residualElectronBasisLift r (indicatorConstLp 2 hs hfinite.ne (1:ℂ)) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hfinite.ne) (c := r),
        residualElectronBasisLift_ae r (indicatorConstLp 2 hs hfinite.ne (1:ℂ)),
        indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hfinite.ne) (c := (1:ℂ))] with x hr hl hc
      rw [hr,hl,hc]
      by_cases hx : x ∈ s <;> simp [hx]
    rw [heq]
    exact hlift _ r
  · intro f g hf hg hdis hj hk
    exact C.add_mem hj hk

end Spatial.Analysis
