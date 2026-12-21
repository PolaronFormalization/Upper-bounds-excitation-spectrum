import ExcitationUpperBound.Pekar.Hessian.HessianGramOperator
import ExcitationUpperBound.Analysis.Riesz.RieszRealField
import ExcitationUpperBound.Pekar.Density.DensityMapInterpolation

/-! The actual real forcing/density adjoint identity behind the joint
Hessian square. Reality of I₁ on every real L² input is already proved. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace
namespace Spatial.Analysis

private lemma forcing_sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← forcing_sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩
private local instance : ENNReal.HolderConjugate (6 / 5) 6 := by
  constructor
  rw [← forcing_sixFifths_coe, ← ENNReal.coe_inv (by norm_num : (6 / 5 : ℝ≥0) ≠ 0)]
  have h6 : ((6 : ℝ≥0) : ℝ≥0∞) = 6 := by norm_num
  rw [← h6, ← ENNReal.coe_inv (by norm_num : (6 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
  norm_num

private lemma forcing_real_inner_eq_re (x y : Spatial.OnePhonon) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

/-- Exact primary/dual pairing with the original real electron and field. -/
theorem hessianRieszProduct_crossDensity_pairing (u h : SobolevWeakSpace 1)
    (hreal : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      (u.val (SobolevMultiIndex.zero 1) x).im = 0)
    (η : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :
    (⟪hessianRieszProduct (u.val (SobolevMultiIndex.zero 1)) (sobolev_memLp_three u)
      (hessianRealFieldInclusion η), h.val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
      (⟪sobolevCrossDensityField u h, hessianRealFieldInclusion η⟫_ℂ).re := by
  let P := hessianRieszProduct (u.val (SobolevMultiIndex.zero 1)) (sobolev_memLp_three u)
    (hessianRealFieldInclusion η)
  let g := ((sobolevCrossDensity_memLp_sixFifths u h).ofReal (K := ℂ)).toLp
    (fun x => (sobolevCrossDensity u h x : ℂ))
  have hg : g =ᵐ[volume] (fun x => (sobolevCrossDensity u h x : ℂ)) := MemLp.coeFn_toLp _
  have hd : ⟪sobolevCrossDensityField u h, hessianRealFieldInclusion η⟫_ℂ =
      ∫ x, star (g x) * rieszSobolevOperator (hessianRealFieldInclusion η) x :=
    rieszDualSobolevOperator_pairing g (hessianRealFieldInclusion η)
  have hl := Complex.reCLM.integral_comp_comm
    (L2.integrable_inner (𝕜 := ℂ) P (h.val (SobolevMultiIndex.zero 1)))
  change (∫ x, (⟪P x, h.val (SobolevMultiIndex.zero 1) x⟫_ℂ).re) =
    (∫ x, ⟪P x, h.val (SobolevMultiIndex.zero 1) x⟫_ℂ).re at hl
  have hr := Complex.reCLM.integral_comp_comm
    (Lp.integrable_conjugatePairing g (rieszSobolevOperator (hessianRealFieldInclusion η)))
  change (∫ x, (star (g x) * rieszSobolevOperator (hessianRealFieldInclusion η) x).re) =
    (∫ x, star (g x) * rieszSobolevOperator (hessianRealFieldInclusion η) x).re at hr
  change (⟪P, h.val (SobolevMultiIndex.zero 1)⟫_ℂ).re = _
  rw [hd, L2.inner_def, ← hl, ← hr]
  apply integral_congr_ae
  filter_upwards [hessianRieszProduct_ae (u.val (SobolevMultiIndex.zero 1))
      (sobolev_memLp_three u) (hessianRealFieldInclusion η), hg, hreal,
    rieszSobolevOperator_realField_im_ae η] with x hp hgx hu hi
  change P x = u.val (SobolevMultiIndex.zero 1) x *
    rieszSobolevOperator (hessianRealFieldInclusion η) x at hp
  change g x = (sobolevCrossDensity u h x : ℂ) at hgx
  rw [hp, hgx, RCLike.inner_apply']
  simp only [sobolevCrossDensity, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, hu, hi,
    mul_zero, zero_mul, neg_zero, sub_zero, add_zero, zero_add]
  ring

/-- The forcing −2ψ I₁η has exactly the source field-cross coefficient. -/
theorem hessianElectronForcing_crossDensity_pairing (u h : SobolevWeakSpace 1)
    (hreal : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      (u.val (SobolevMultiIndex.zero 1) x).im = 0)
    (η : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ⟪hessianElectronForcing (u.val (SobolevMultiIndex.zero 1)) (sobolev_memLp_three u)
      (hessianRealFieldInclusion η), h.val (SobolevMultiIndex.zero 1)⟫_ℝ =
      -2 * ⟪hessianRealFieldInclusion η, sobolevCrossDensityField u h⟫_ℝ := by
  rw [forcing_real_inner_eq_re]
  have hs : (⟪hessianElectronForcing (u.val (SobolevMultiIndex.zero 1)) (sobolev_memLp_three u)
      (hessianRealFieldInclusion η), h.val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
      -2 * (⟪hessianRieszProduct (u.val (SobolevMultiIndex.zero 1)) (sobolev_memLp_three u)
        (hessianRealFieldInclusion η), h.val (SobolevMultiIndex.zero 1)⟫_ℂ).re := by
    change (⟪(-2 : ℂ) • hessianRieszProduct
      (u.val (SobolevMultiIndex.zero 1)) (sobolev_memLp_three u)
      (hessianRealFieldInclusion η), h.val (SobolevMultiIndex.zero 1)⟫_ℂ).re = _
    rw [inner_smul_left]
    norm_num [Complex.mul_re]
  rw [hs, hessianRieszProduct_crossDensity_pairing u h hreal η,
    ← forcing_real_inner_eq_re, real_inner_comm]

end Spatial.Analysis
