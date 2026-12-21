import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelWronskian
import ExcitationUpperBound.Pekar.UnitChoquardCrossTesting

/-! Strict positive Q-testing excludes positive initial data. Every source
and the Volterra term is an actual L² class, with integrability already
derived from the original H¹ representatives. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Interval InnerProductSpace
namespace Spatial.Analysis

lemma radialHomogeneousVolterraTerm_pos_of_initial
    (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (hflux : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv v t)
      (r ^ 2 * ((1 - (pekarUnitChoquardPotential (r • momentumAxis 2)).re) * v r +
        radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v r)) r)
    (hv0 : 0 < v 0) {r : ℝ} (hr : 0 < r) :
    0 < radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v r := by
  have hpos := radialHomogeneous_positive_of_initial v hv hflux hv0
  have hi : 0 < ∫ s in (0 : ℝ)..r,
      radialVolterraKernel r s * pekarUnitChoquardRadialProfile s * v s := by
    have hk : Continuous (radialVolterraKernel r) :=
      continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (((hk.mul pekarUnitChoquardRadialProfile_continuous).mul hv.continuous).intervalIntegrable 0 r)
    · intro s hs
      exact mul_pos (mul_pos (radialVolterraKernel_pos hr hs)
        (pekarUnitChoquardRadialProfile_pos s)) (hpos s hs.1.le)
    · exact hr
  exact mul_pos (mul_pos (by positivity) (pekarUnitChoquardRadialProfile_pos r)) hi

/-- The actual weak homogeneous equation and its derived classical flux
cannot have positive initial data. No strict pairing is assumed. -/
theorem radialHomogeneous_no_positive_initial
    (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) (h : SobolevWeakSpace 1)
    (hh : h.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (v ‖x‖ : ℂ)))
    (f : Spatial.OnePhonon)
    (hf : f =ᵐ[volume] (fun x => pekarUnitChoquardPotential x *
      h.val (SobolevMultiIndex.zero 1) x -
      (radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v ‖x‖ : ℂ)))
    (hweak : WeakLaplacianEquation 1 (h.val (SobolevMultiIndex.zero 1)) f)
    (hflux : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv v t)
      (r ^ 2 * ((1 - (pekarUnitChoquardPotential (r • momentumAxis 2)).re) * v r +
        radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v r)) r)
    (hv0 : 0 < v 0) : False := by
  let W : Spatial.EuclideanSpace3 → ℂ := fun x =>
    (radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v ‖x‖ : ℂ)
  have hW := pekarUnitChoquard_volterraTerm_memLp_two v hv.continuous h hh
  let w : Spatial.OnePhonon := hW.toLp W
  have hw : w =ᵐ[volume] W := hW.coeFn_toLp
  have hfw : f =ᵐ[volume] (fun x => pekarUnitChoquardPotential x *
      h.val (SobolevMultiIndex.zero 1) x - w x) := by
    filter_upwards [hf, hw] with x hx hy
    rw [hx, hy]
  have hz := pekarUnitChoquard_homogeneous_cross_test
    (h.val (SobolevMultiIndex.zero 1)) f w hfw hweak
  let Q : Spatial.OnePhonon := pekarUnitChoquard.val (SobolevMultiIndex.zero 1)
  let H : Spatial.EuclideanSpace3 → ℝ := fun x => (⟪Q x, w x⟫_ℂ).re
  have hHi : Integrable H (volume : Measure Spatial.EuclideanSpace3) := by
    have hi := (L2.integrable_inner (𝕜 := ℂ) Q w).re
    exact hi
  have hHpos : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), 0 < H x := by
    filter_upwards [pekarUnitChoquard_zeroth_ae, hw,
      show ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, x ≠ 0 from ae_iff.mpr (by simp)]
      with x hx hy hxn
    change Q x = pekarUnitChoquardRepresentative x at hx
    have hWpos := radialHomogeneousVolterraTerm_pos_of_initial v hv hflux hv0
      (norm_pos_iff.mpr hxn)
    dsimp only [H]
    rw [hx, hy, pekarUnitChoquardRepresentative_radial_profile]
    change (⟪(pekarUnitChoquardRadialProfile ‖x‖ : ℂ),
      (radialHomogeneousVolterraTerm pekarUnitChoquardRadialProfile v ‖x‖ : ℂ)⟫_ℂ).re > 0
    simp only [RCLike.inner_apply', Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos (pekarUnitChoquardRadialProfile_pos _) hWpos
  have hsupport : Function.support H =ᵐ[(volume : Measure Spatial.EuclideanSpace3)] univ := by
    filter_upwards [hHpos] with x hx
    simp only [Function.mem_support, mem_univ, iff_true]
    exact hx.ne'
  have hIntegralPos : 0 < ∫ x, H x := by
    apply (integral_pos_iff_support_of_nonneg_ae (hHpos.mono (fun _ hx => hx.le)) hHi).mpr
    rw [measure_congr hsupport]
    exact isOpen_univ.measure_pos (volume : Measure Spatial.EuclideanSpace3) univ_nonempty
  have hIntegralZero : (∫ x, H x) = 0 := by
    have he := integral_re (L2.integrable_inner (𝕜 := ℂ) Q w)
    change (∫ x, H x) = (∫ x, ⟪Q x, w x⟫_ℂ).re at he
    rw [← L2.inner_def] at he
    rw [hz] at he
    exact he
  linarith

end Spatial.Analysis
