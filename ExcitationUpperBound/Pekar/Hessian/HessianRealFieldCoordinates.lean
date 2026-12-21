import ExcitationUpperBound.Pekar.Hessian.HessianResponseColumnSummability
import ExcitationUpperBound.Analysis.HilbertOrthonormalSeries

/-! The source real field is literally real L². Its canonical inclusion in
the original complex one-phonon space preserves inner products and finite
projections. No real basis is postulated here. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis

/-- The canonical real-linear inclusion of the source real field into L²(ℂ). -/
def hessianRealFieldInclusion :
    Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3) →L[ℝ] Spatial.OnePhonon :=
  Complex.ofRealCLM.compLpL 2 volume

lemma hessianRealFieldInclusion_ae
    (f : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :
    hessianRealFieldInclusion f =ᵐ[volume] (fun x => (f x : ℂ)) :=
  Complex.ofRealCLM.coeFn_compLpL f

/-- Real orthogonality is genuine complex orthogonality after this inclusion. -/
lemma hessianRealFieldInclusion_inner
    (f g : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ⟪hessianRealFieldInclusion f, hessianRealFieldInclusion g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x, (⟪f x, g x⟫_ℝ : ℂ) := by
      apply integral_congr_ae
      filter_upwards [hessianRealFieldInclusion_ae f, hessianRealFieldInclusion_ae g]
        with x hx hy
      rw [hx, hy, RCLike.inner_apply', Real.inner_apply]
      change (starRingEnd ℂ) (f x : ℂ) * (g x : ℂ) = ((f x * g x : ℝ) : ℂ)
      rw [Complex.conj_ofReal, Complex.ofReal_mul]
    _ = _ := Complex.ofRealCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℝ) f g)

lemma norm_hessianRealFieldInclusion
    (f : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖hessianRealFieldInclusion f‖ = ‖f‖ := by
  have hs : ‖hessianRealFieldInclusion f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hessianRealFieldInclusion_inner]
    change ((⟪f, f⟫_ℝ : ℝ) : ℂ).re = ‖f‖ ^ 2
    rw [Complex.ofReal_re, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (hessianRealFieldInclusion f), norm_nonneg f]

/-- The real-field inclusion is an actual linear isometry. -/
def hessianRealFieldIsometry :
    Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3) →ₗᵢ[ℝ] Spatial.OnePhonon :=
  ⟨hessianRealFieldInclusion.toLinearMap, norm_hessianRealFieldInclusion⟩

lemma orthonormal_hessianRealFieldInclusion {ι : Type*}
    (e : ι → Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3))
    (he : Orthonormal ℝ e) : Orthonormal ℂ (fun j => hessianRealFieldInclusion (e j)) := by
  classical
  rw [orthonormal_iff_ite] at he ⊢
  intro i j
  rw [hessianRealFieldInclusion_inner, he i j]
  split_ifs <;> simp only [Complex.ofReal_one, Complex.ofReal_zero]

/-- The literal real P_N, without a totality or basis hypothesis. -/
def hessianRealFiniteProjection
    (e : ℕ → Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) (N : ℕ)
    (f : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :=
  ∑ j ∈ Finset.range N, ⟪e j, f⟫_ℝ • e j

/-- Real P_N is exactly the corresponding complex finite sum; no factor of
2 or derivative-parity assertion enters this identification. -/
lemma hessianRealFieldInclusion_finiteProjection
    (e : ℕ → Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) (N : ℕ)
    (f : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :
    hessianRealFieldInclusion (hessianRealFiniteProjection e N f) =
      ∑ j ∈ Finset.range N,
        ⟪hessianRealFieldInclusion (e j), hessianRealFieldInclusion f⟫_ℂ •
          hessianRealFieldInclusion (e j) := by
  unfold hessianRealFiniteProjection
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul, hessianRealFieldInclusion_inner]
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _

/-- Every real-orthonormal field family satisfies the actual complex-kernel
column estimate, with precisely the same constant. -/
theorem hessianElectronResponse_real_finiteFamily_bound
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
      c * ‖h‖ ^ 2 ≤ pekarElectronForm u h) {n : ℕ}
    (e : Fin n → Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3))
    (he : Orthonormal ℝ e) :
    (∑ j, pekarElectronForm u (hessianElectronResponse u hmass henergy r hr hpos hu
      ψ h3 (hessianRealFieldInclusion (e j)))) ≤
      (4 / c) * ‖hessianMomentumKernelClass (h2.toLp ψ)‖ ^ 2 := by
  exact hessianElectronResponse_finiteFamily_bound u hmass henergy r hr hpos hu
    ψ h1 h2 h3 c hc hco _ (orthonormal_hessianRealFieldInclusion e he)

end Spatial.Analysis
