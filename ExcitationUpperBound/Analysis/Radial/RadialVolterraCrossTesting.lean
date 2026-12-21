import ExcitationUpperBound.Analysis.Radial.RadialVolterraComparison
import ExcitationUpperBound.Analysis.WeakEllipticFourierCharacterization

/-! Cross-testing is justified for the actual L² weak equations by the
verified real Fourier symbol. Its positive integrand is proved integrable,
not imposed as a separate hypothesis. -/
noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma weakLaplacianEquation_cross_inner (μ : ℝ)
    (u v f g : Spatial.OnePhonon)
    (hu : WeakLaplacianEquation μ u f) (hv : WeakLaplacianEquation μ v g) :
    ⟪f, v⟫_ℂ = ⟪u, g⟫_ℂ := by
  have huf := weakLaplacianEquation_fourier_ae μ u f hu
  have hvg := weakLaplacianEquation_fourier_ae μ v g hv
  rw [← physicalFourierUnitary.inner_map_map f v,
    ← physicalFourierUnitary.inner_map_map u g, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [huf, hvg] with k hk hl
  rw [← hk, ← hl]
  change ⟪((‖k‖ ^ 2 + μ : ℝ) : ℂ) • physicalFourierUnitary u k,
      physicalFourierUnitary v k⟫_ℂ =
    ⟪physicalFourierUnitary u k,
      ((‖k‖ ^ 2 + μ : ℝ) : ℂ) • physicalFourierUnitary v k⟫_ℂ
  exact (inner_smul_real_left _ _ _).trans (inner_smul_real_right _ _ _).symm

/-- Two strictly positive ordinary representatives cannot solve weak
elliptic equations with strictly ordered bounded-potential source terms.
The sources here are genuine L² classes and the product integral is derived
from their inner products. Later applications must supply both weak PDEs. -/
theorem radialVolterra_cross_testing_contradiction
    (u v f g : Spatial.OnePhonon) (P Q A B : Spatial.EuclideanSpace3 → ℝ)
    (hu : WeakLaplacianEquation 1 u f) (hv : WeakLaplacianEquation 1 v g)
    (hP : u =ᵐ[volume] fun x => (P x : ℂ))
    (hQ : v =ᵐ[volume] fun x => (Q x : ℂ))
    (hf : f =ᵐ[volume] fun x => (((2 - A x) * P x : ℝ) : ℂ))
    (hg : g =ᵐ[volume] fun x => (((2 - B x) * Q x : ℝ) : ℂ))
    (hPpos : ∀ x, 0 < P x) (hQpos : ∀ x, 0 < Q x)
    (hAB : ∀ x : Spatial.EuclideanSpace3, x ≠ 0 → B x < A x) : False := by
  let F : Spatial.EuclideanSpace3 → ℝ := fun x => (A x - B x) * P x * Q x
  let H : Spatial.EuclideanSpace3 → ℂ := fun x =>
    ⟪u x, g x⟫_ℂ - ⟪f x, v x⟫_ℂ
  have hHi : Integrable H (volume : Measure Spatial.EuclideanSpace3) :=
    (L2.integrable_inner (𝕜 := ℂ) u g).sub (L2.integrable_inner (𝕜 := ℂ) f v)
  have he : (fun x => (H x).re) =ᵐ[volume] F := by
    filter_upwards [hP, hQ, hf, hg] with x hx hy hfx hgx
    dsimp only [H, F]
    rw [hx, hy, hfx, hgx]
    simp only [RCLike.inner_apply', Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
    ring
  have hFi : Integrable F (volume : Measure Spatial.EuclideanSpace3) := by
    have hr := hHi.re
    change Integrable (fun x : Spatial.EuclideanSpace3 => (H x).re) volume at hr
    exact hr.congr he
  have hcross := weakLaplacianEquation_cross_inner 1 u v f g hu hv
  have hz : (∫ x, H x) = 0 := by
    dsimp only [H]
    rw [integral_sub (L2.integrable_inner (𝕜 := ℂ) u g)
      (L2.integrable_inner (𝕜 := ℂ) f v), ← L2.inner_def, ← L2.inner_def, hcross, sub_self]
  have hzR : (∫ x, F x) = 0 := by
    have hir := integral_re hHi
    change (∫ x, (H x).re) = (∫ x, H x).re at hir
    rw [← integral_congr_ae he, hir, hz]
    rfl
  have hp : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), 0 < F x := by
    filter_upwards [ae_iff.mpr (show volume {x : Spatial.EuclideanSpace3 | ¬ x ≠ 0} = 0 by simp)] with x hx
    exact mul_pos (mul_pos (sub_pos.mpr (hAB x hx)) (hPpos x)) (hQpos x)
  have hs : Function.support F =ᵐ[(volume : Measure Spatial.EuclideanSpace3)] univ := by
    filter_upwards [hp] with x hx
    simp only [Function.mem_support, mem_univ, iff_true]
    exact ne_of_gt hx
  have hpos : 0 < ∫ x, F x := by
    apply (integral_pos_iff_support_of_nonneg_ae (hp.mono (fun _ h => h.le)) hFi).mpr
    rw [measure_congr hs]
    exact isOpen_univ.measure_pos (volume : Measure Spatial.EuclideanSpace3) univ_nonempty
  linarith

end Spatial.Analysis
