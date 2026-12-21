import ExcitationUpperBound.Pekar.Functional.MassLoss
import ExcitationUpperBound.Pekar.ScalarScaling
import ExcitationUpperBound.Analysis.Sobolev.SobolevCrossDensity
import ExcitationUpperBound.Analysis.Riesz.HomogeneousSobolevCompletion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Actual real-parameter first variation. The cubic mass inequality makes
K(u+th)-e(1)mass(u+th)^3 nonnegative, and Fermat gives stationarity without
assuming a normalized-curve or Euler equation packet. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal NNReal
namespace Spatial.Analysis

private local instance : Fact (1 ≤ (6 / 5 : ENNReal)) := ⟨by
  have he : ENNReal.ofReal (6 / 5 : ℝ) = (6 / 5 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [← he]
  simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 6 / 5 by norm_num)⟩

lemma sobolevCrossDensity_real_smul_right_ae (t : ℝ) (u h : SobolevWeakSpace 1) :
    sobolevCrossDensity u (t • h) =ᵐ[volume] (fun x => t * sobolevCrossDensity u h x) := by
  filter_upwards [Lp.coeFn_smul t (h.val (SobolevMultiIndex.zero 1))] with x hx
  change (t • h).val (SobolevMultiIndex.zero 1) x =
    t • h.val (SobolevMultiIndex.zero 1) x at hx
  unfold sobolevCrossDensity
  rw [hx, Complex.real_smul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, add_zero, sub_zero]
  ring

lemma sobolevCrossDensityField_real_smul_right (t : ℝ) (u h : SobolevWeakSpace 1) :
    sobolevCrossDensityField u (t • h) = t • sobolevCrossDensityField u h := by
  let hA := (sobolevCrossDensity_memLp_sixFifths u (t • h)).ofReal (K := ℂ)
  let hB := (sobolevCrossDensity_memLp_sixFifths u h).ofReal (K := ℂ)
  have he : hA.toLp (fun x => (sobolevCrossDensity u (t • h) x : ℂ)) =
      t • hB.toLp (fun x => (sobolevCrossDensity u h x : ℂ)) := by
    apply Lp.ext
    filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp,
      sobolevCrossDensity_real_smul_right_ae t u h,
      Lp.coeFn_smul t (hB.toLp (fun x => (sobolevCrossDensity u h x : ℂ)))]
      with x ha hb hr hs
    simp only [Pi.smul_apply] at hs
    have hc : (sobolevCrossDensity u (t • h) x : ℂ) =
        t • (sobolevCrossDensity u h x : ℂ) := by
      rw [hr, Complex.ofReal_mul, Complex.real_smul]
    exact ha.trans (hc.trans ((congrArg (fun z : ℂ => t • z) hb).symm.trans hs.symm))
  change rieszDualSobolevOperator (hA.toLp (fun x => (sobolevCrossDensity u (t • h) x : ℂ))) =
    t • rieszDualSobolevOperator (hB.toLp (fun x => (sobolevCrossDensity u h x : ℂ)))
  rw [he]
  exact (rieszDualSobolevOperator.restrictScalars ℝ).map_smul t _

/-- All coefficients are existing genuine L² Riesz fields. -/
theorem pekarDensityField_real_variation (t : ℝ) (u h : SobolevWeakSpace 1) :
    pekarDensityField (u + t • h) = pekarDensityField u +
      (2 * t) • sobolevCrossDensityField u h + (t ^ 2) • pekarDensityField h := by
  have he := riesz_sobolevCoulombDensity_add u (t • h)
  change pekarDensityField (u + t • h) = pekarDensityField u +
    (2 : ℝ) • sobolevCrossDensityField u (t • h) + pekarDensityField (t • h) at he
  rw [sobolevCrossDensityField_real_smul_right, pekarDensityField_real_smul] at he
  have hc : ((t ^ 2 : ℝ) : ℂ) • pekarDensityField h = (t ^ 2 : ℝ) • pekarDensityField h := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul ((t ^ 2 : ℝ) : ℂ) (pekarDensityField h),
      Lp.coeFn_smul (t ^ 2 : ℝ) (pekarDensityField h)] with x hcomplex hreal
    simp only [Pi.smul_apply] at hcomplex hreal
    rw [hcomplex, hreal, Complex.real_smul, smul_eq_mul]
  rw [hc] at he
  simpa only [smul_smul] using he

theorem hasDerivAt_pekarDensityField_real_variation (u h : SobolevWeakSpace 1) :
    HasDerivAt (fun t : ℝ => pekarDensityField (u + t • h))
      ((2 : ℝ) • sobolevCrossDensityField u h) 0 := by
  have hd := ((hasDerivAt_const (0 : ℝ) (pekarDensityField u)).add
    (((hasDerivAt_id (0 : ℝ)).const_mul 2).smul_const (sobolevCrossDensityField u h))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).smul_const (pekarDensityField h))
  have hd' : HasDerivAt (fun t : ℝ => pekarDensityField u +
      (2 * t) • sobolevCrossDensityField u h + t ^ 2 • pekarDensityField h)
      ((2 : ℝ) • sobolevCrossDensityField u h) 0 := by
    convert hd using 1 <;>
      first | rfl | norm_num [Pi.add_apply, Pi.pow_apply]
  apply hd'.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => pekarDensityField_real_variation t u h

private lemma affine_real_curve_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x y : F) : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
  convert (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const y) using 1 <;>
    first | rfl | norm_num [Pi.add_apply]

private lemma complex_curve_norm_sq_deriv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [NormedSpace ℝ F] {f : ℝ → F} {f' : F}
    (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun t => ‖f t‖ ^ 2) (2 * (inner ℂ (f 0) f').re) 0 := by
  have hi := hf.inner ℂ hf
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hi
  have hr' : HasDerivAt (fun t => (inner ℂ (f t) (f t)).re)
      ((inner ℂ (f 0) f' + inner ℂ f' (f 0)).re) 0 := by
    convert hr using 1 <;> first | rfl | simp only [Function.comp_def, Complex.reCLM_apply]
  convert hr' using 1
  · funext t
    exact norm_sq_eq_re_inner (𝕜 := ℂ) (f t)
  · have hs : (inner ℂ f' (f 0)).re = (inner ℂ (f 0) f').re :=
      inner_re_symm (𝕜 := ℂ) f' (f 0)
    rw [Complex.add_re, hs]
    ring

lemma hasDerivAt_pekar_kinetic_variation (u h : SobolevWeakSpace 1) :
    HasDerivAt (fun t : ℝ => sobolevGradientNorm (u + t • h) ^ 2)
      (2 * (inner ℂ (sobolevGradientCLM u) (sobolevGradientCLM h)).re) 0 := by
  have hd := affine_real_curve_deriv (sobolevGradientCLM u) (sobolevGradientCLM h)
  have he : (fun t : ℝ => sobolevGradientCLM (u + t • h)) =
      (fun t => sobolevGradientCLM u + t • sobolevGradientCLM h) := by
    funext t
    rw [map_add]
    exact congrArg (fun z => sobolevGradientCLM u + z)
      ((sobolevGradientCLM.restrictScalars ℝ).map_smul t h)
  rw [← he] at hd
  simpa only [sobolevGradientCLM_norm, zero_smul, add_zero] using complex_curve_norm_sq_deriv hd

lemma hasDerivAt_pekar_mass_variation (u h : SobolevWeakSpace 1) :
    HasDerivAt (fun t : ℝ => ‖(u + t • h).val (SobolevMultiIndex.zero 1)‖ ^ 2)
      (2 * (inner ℂ (u.val (SobolevMultiIndex.zero 1))
        (h.val (SobolevMultiIndex.zero 1))).re) 0 := by
  let L := sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)
  have hd := affine_real_curve_deriv (L u) (L h)
  have he : (fun t : ℝ => L (u + t • h)) = (fun t => L u + t • L h) := by
    funext t
    rw [map_add]
    exact congrArg (fun z => L u + z) ((L.restrictScalars ℝ).map_smul t h)
  rw [← he] at hd
  change HasDerivAt (fun t : ℝ => ‖L (u + t • h)‖ ^ 2)
    (2 * (inner ℂ (L u) (L h)).re) 0
  simpa only [zero_smul, add_zero] using complex_curve_norm_sq_deriv hd

theorem hasDerivAt_pekarElectronEnergy_real_variation (u h : SobolevWeakSpace 1) :
    HasDerivAt (fun t : ℝ => pekarElectronEnergy (u + t • h))
      (2 * (inner ℂ (sobolevGradientCLM u) (sobolevGradientCLM h)).re -
        4 * (inner ℂ (pekarDensityField u) (sobolevCrossDensityField u h)).re) 0 := by
  have hf := complex_curve_norm_sq_deriv (hasDerivAt_pekarDensityField_real_variation u h)
  have hf' : HasDerivAt (fun t : ℝ => ‖pekarDensityField (u + t • h)‖ ^ 2)
      (4 * (inner ℂ (pekarDensityField u) (sobolevCrossDensityField u h)).re) 0 := by
    simp only [zero_smul, add_zero] at hf
    convert hf using 1
    rw [inner_smul_right_eq_smul]
    change 4 * RCLike.re (inner ℂ (pekarDensityField u) (sobolevCrossDensityField u h)) =
      2 * RCLike.re ((2 : ℝ) • inner ℂ (pekarDensityField u) (sobolevCrossDensityField u h))
    rw [RCLike.smul_re]
    ring
  exact (hasDerivAt_pekar_kinetic_variation u h).sub hf'

/-- Real stationarity for every genuine H¹ direction, with the exact source
coefficient and multiplier. The complex pairing identity is a later endpoint. -/
theorem pekar_minimizer_real_stationarity (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) (h : SobolevWeakSpace 1) :
    (inner ℂ (sobolevGradientCLM u) (sobolevGradientCLM h)).re -
      2 * (inner ℂ (pekarDensityField u) (sobolevCrossDensityField u h)).re =
        3 * pekarMassEnergy 1 *
          (inner ℂ (u.val (SobolevMultiIndex.zero 1)) (h.val (SobolevMultiIndex.zero 1))).re := by
  let P : ℝ → ℝ := fun t => pekarElectronEnergy (u + t • h) -
    pekarMassEnergy 1 * (‖(u + t • h).val (SobolevMultiIndex.zero 1)‖ ^ 2) ^ 3
  have hP : P 0 = 0 := by simp [P, hmass, henergy]
  have hmin : IsLocalMin P 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), P 0 ≤ P t
    rw [hP]
    exact Eventually.of_forall fun t => sub_nonneg.mpr (by
      simpa only [mul_comm] using pekarElectronEnergy_ge_cubic_mass (u + t • h))
  have hd := (hasDerivAt_pekarElectronEnergy_real_variation u h).sub
    (((hasDerivAt_pekar_mass_variation u h).pow 3).const_mul (pekarMassEnergy 1))
  have hd' := hmin.hasDerivAt_eq_zero hd
  simp only [zero_smul, add_zero, hmass, one_pow, mul_one, Nat.cast_ofNat] at hd'
  nlinarith [hd']

theorem pekar_minimizer_first_variation (u h : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    (inner ℂ (sobolevGradientCLM u) (sobolevGradientCLM h)).re -
      2 * (inner ℂ (pekarDensityField u) (sobolevCrossDensityField u h)).re =
        3 * pekarMassEnergy 1 *
          (inner ℂ (u.val (SobolevMultiIndex.zero 1)) (h.val (SobolevMultiIndex.zero 1))).re :=
  pekar_minimizer_real_stationarity u hmass henergy h

end Spatial.Analysis
