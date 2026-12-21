import ExcitationUpperBound.Pekar.Hessian.HessianForcingDensityPairing

/-! The full complex adjoint identity for a real electron cross density. -/

noncomputable section

namespace Spatial.Analysis

open MeasureTheory
open scoped InnerProductSpace

/-- Contracting ψ I₁ against a second real electron gives exactly the
already defined Riesz cross-density field. This is a complex Hilbert
identity, so it applies to arbitrary complex test fields. -/
theorem hessianRieszProduct_adjoint_crossDensity (u v : SobolevWeakSpace 1)
    (hu : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      (u.val (SobolevMultiIndex.zero 1) x).im = 0)
    (hv : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      (v.val (SobolevMultiIndex.zero 1) x).im = 0) :
    (hessianRieszProduct (u.val (SobolevMultiIndex.zero 1)) (sobolev_memLp_three u)).adjoint
      (v.val (SobolevMultiIndex.zero 1)) = sobolevCrossDensityField u v := by
  let g := ((sobolevCrossDensity_memLp_sixFifths u v).ofReal (K := ℂ)).toLp
    (fun x => (sobolevCrossDensity u v x : ℂ))
  have hg : g =ᵐ[volume] (fun x => (sobolevCrossDensity u v x : ℂ)) := MemLp.coeFn_toLp _
  apply ext_inner_right ℂ
  intro η
  change ⟪(hessianRieszProduct (u.val (SobolevMultiIndex.zero 1)) (sobolev_memLp_three u)).adjoint
      (v.val (SobolevMultiIndex.zero 1)),η⟫_ℂ = ⟪rieszDualSobolevOperator g,η⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def, rieszDualSobolevOperator_pairing]
  apply integral_congr_ae
  filter_upwards [hessianRieszProduct_ae (u.val (SobolevMultiIndex.zero 1))
    (sobolev_memLp_three u) η, hg, hu, hv] with x hp hgx hux hvx
  rw [hp, hgx, RCLike.inner_apply']
  have hc : (sobolevCrossDensity u v x : ℂ) =
      u.val (SobolevMultiIndex.zero 1) x * v.val (SobolevMultiIndex.zero 1) x := by
    apply Complex.ext
    · simp only [sobolevCrossDensity, Complex.ofReal_re, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im, hux, hvx, neg_zero,
        mul_zero, sub_zero]
    · simp only [Complex.ofReal_im, Complex.mul_im, hux, hvx, mul_zero, zero_mul, add_zero]
  rw [hc, star_mul]
  have hs : star (u.val (SobolevMultiIndex.zero 1) x) = u.val (SobolevMultiIndex.zero 1) x := by
    apply Complex.ext <;> simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, hux, neg_zero]
  rw [hs]
  simp only [starRingEnd_apply]
  ring

/-- The bounded product depends only on the electron's almost-everywhere class. -/
theorem hessianRieszProduct_congr_ae
    (ψ χ : Spatial.EuclideanSpace3 → ℂ) (hψ : MemLp ψ 3 volume) (hχ : MemLp χ 3 volume)
    (he : ψ =ᵐ[volume] χ) :
    hessianRieszProduct ψ hψ = hessianRieszProduct χ hχ := by
  apply ContinuousLinearMap.ext
  intro η
  apply Lp.ext
  filter_upwards [hessianRieszProduct_ae ψ hψ η, hessianRieszProduct_ae χ hχ η, he]
    with x hp hq hx
  rw [hp, hq, hx]

end Spatial.Analysis
