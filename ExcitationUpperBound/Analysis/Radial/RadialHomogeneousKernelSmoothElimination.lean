import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelClassicalZero
import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelLinearity
import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelPotentialGap

/-! Exact smooth radial L₊ kernel elimination. Arbitrary weak-kernel
regularity is a separate prerequisite and is not assumed by this result. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff
namespace Spatial.Analysis

private lemma dilation_real_radial (x y : Spatial.EuclideanSpace3) (hxy : ‖x‖ = ‖y‖) :
    pekarUnitDilationRealRepresentative x = pekarUnitDilationRealRepresentative y := by
  rw [pekarUnitDilationRealRepresentative_radial, pekarUnitDilationRealRepresentative_radial, hxy]

lemma pekarUnitDilation_spatial_sigma :
    radialHomogeneousSigma (radialHomogeneousProfile pekarUnitDilationRealRepresentative) =
      (pekarUnitChoquardPotential 0).re := by
  have he : radialHomogeneousSigma (radialHomogeneousProfile pekarUnitDilationRealRepresentative) =
      radialHomogeneousSigma pekarUnitDilationRadialProfile := by
    unfold radialHomogeneousSigma
    apply congrArg (fun a : ℝ => 4 * Real.pi * a)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hprof : radialHomogeneousProfile pekarUnitDilationRealRepresentative r =
        pekarUnitDilationRadialProfile r := by
      unfold radialHomogeneousProfile
      rw [pekarUnitDilationRealRepresentative_radial, norm_smul, Real.norm_of_nonneg hr.le,
        momentumAxis_norm, mul_one]
    rw [hprof]
  exact he.trans pekarUnitDilationRadialProfile_sigma.2

lemma pekarUnitDilation_homogeneous_response (x : Spatial.EuclideanSpace3) :
    pekarUnitHomogeneousExpression pekarUnitDilationRealRepresentative x =
      (2 : ℂ) * (((pekarUnitChoquardPotential 0).re - 1 : ℝ) : ℂ) *
        pekarUnitChoquardRepresentative x := by
  have h := (pekarUnitLinearized_rank_one pekarUnitDilationRealRepresentative
    pekarUnitDilationRealRepresentative_contDiff dilation_real_radial
    pekarUnitDilationSobolev pekarUnitDilationSobolev_real_ae).2 x
  rw [pekarUnitDilation_linearized_spatial, pekarUnitDilation_spatial_sigma] at h
  simp only [Complex.real_smul] at h
  push_cast at h ⊢
  linear_combination -h

/-- A genuine original H¹ vector with smooth real radial representative
and zero literal L₊ expression vanishes. No regularity of an arbitrary weak
null vector is silently added to the full nondegeneracy theorem. -/
theorem pekarUnitLinearized_smooth_radial_kernel_trivial
    (P : Spatial.EuclideanSpace3 → ℝ) (hP : ContDiff ℝ ∞ P)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → P x = P y)
    (h : SobolevWeakSpace 1)
    (hh : h.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (P x : ℂ)))
    (hkernel : ∀ x, pekarUnitLinearizedExpression P x = 0) :
    (∀ x, P x = 0) ∧ h = 0 := by
  let S := pekarUnitDilationRealRepresentative
  let d : ℝ := (pekarUnitChoquardPotential 0).re - 1
  let σ : ℝ := radialHomogeneousSigma (radialHomogeneousProfile P)
  let c : ℝ := σ / d
  have hd : 0 < d := sub_pos.mpr pekarUnitChoquardPotential_zero_gt_one
  have hc : c * d = σ := div_mul_cancel₀ σ hd.ne'
  have hcC : (c : ℂ) * (d : ℂ) = (σ : ℂ) := by exact_mod_cast hc
  have hLP (x : Spatial.EuclideanSpace3) :
      pekarUnitHomogeneousExpression P x = (2 : ℂ) * (σ : ℂ) * pekarUnitChoquardRepresentative x := by
    have he := (pekarUnitLinearized_rank_one P hP hrad h hh).2 x
    rw [hkernel x] at he
    simp only [Complex.real_smul] at he
    push_cast at he
    linear_combination -he
  let A : Spatial.EuclideanSpace3 → ℝ := fun x => P x - c * S x
  let a : SobolevWeakSpace 1 := h - (c : ℂ) • pekarUnitDilationSobolev
  have hA : ContDiff ℝ ∞ A := hP.sub (contDiff_const.mul pekarUnitDilationRealRepresentative_contDiff)
  have hAr : ∀ x y, ‖x‖ = ‖y‖ → A x = A y := by
    intro x y hxy
    dsimp only [A]
    rw [hrad x y hxy]
    change P y - c * pekarUnitDilationRealRepresentative x =
      P y - c * pekarUnitDilationRealRepresentative y
    rw [dilation_real_radial x y hxy]
  have ha : a.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (A x : ℂ)) := by
    have he : a.val (SobolevMultiIndex.zero 1) = h.val (SobolevMultiIndex.zero 1) -
        (c : ℂ) • pekarUnitDilationSobolev.val (SobolevMultiIndex.zero 1) := rfl
    rw [he]
    filter_upwards [Lp.coeFn_sub (h.val (SobolevMultiIndex.zero 1))
        ((c : ℂ) • pekarUnitDilationSobolev.val (SobolevMultiIndex.zero 1)),
      Lp.coeFn_smul (c : ℂ) (pekarUnitDilationSobolev.val (SobolevMultiIndex.zero 1)), hh,
      pekarUnitDilationSobolev_real_ae] with x hsub hsmul hx hy
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hsmul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx, hy]
    change (P x : ℂ) - (c : ℂ) * (S x : ℂ) = ((P x - c * S x : ℝ) : ℂ)
    push_cast
    <;> rfl
  have hzero : ∀ x, pekarUnitHomogeneousExpression A x = 0 := by
    intro x
    rw [pekarUnitHomogeneousExpression_sub_const P S hP
      pekarUnitDilationRealRepresentative_contDiff c, hLP, pekarUnitDilation_homogeneous_response]
    change (2 : ℂ) * (σ : ℂ) * pekarUnitChoquardRepresentative x -
      (c : ℂ) * ((2 : ℂ) * (d : ℂ) * pekarUnitChoquardRepresentative x) = 0
    calc
      _ = (2 : ℂ) * ((σ : ℂ) - (c : ℂ) * (d : ℂ)) * pekarUnitChoquardRepresentative x := by ring
      _ = 0 := by rw [hcC, sub_self]; ring
  have hAzero := (radialHomogeneous_zero_of_classical A hA hAr a ha hzero).1
  have hPeq : P = fun x => c * S x := by
    funext x
    have he := hAzero x
    change P x - c * S x = 0 at he
    linarith
  have hc0 : c = 0 := by
    have he := hkernel (0 : Spatial.EuclideanSpace3)
    rw [hPeq, pekarUnitLinearizedExpression_const_mul S pekarUnitDilationRealRepresentative_contDiff c,
      pekarUnitDilation_linearized_spatial] at he
    have hm : (c : ℂ) * ((-2 : ℂ) * pekarUnitChoquardRepresentative 0) =
        ((-2 * c : ℝ) : ℂ) * pekarUnitChoquardRepresentative 0 := by push_cast; ring
    rw [hm] at he
    have hr := congrArg Complex.re he
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hr
    nlinarith [pekarUnitChoquardRepresentative_re_pos (0 : Spatial.EuclideanSpace3)]
  have hPzero : ∀ x, P x = 0 := by
    intro x
    rw [hPeq, hc0]
    change 0 * S x = 0
    exact zero_mul _
  refine ⟨hPzero, ?_⟩
  apply sobolevWeakSpace_zeroth_injective 1
  apply Lp.ext
  filter_upwards [hh] with x hx
  rw [hx, hPzero]
  simp

end Spatial.Analysis
