import ExcitationUpperBound.Pekar.Density.DensityMapCrossBound

/-! The exact Pekar density-field Lipschitz estimate on the original H¹
carrier. In particular it is uniform on every H¹-bounded normalized set. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Spatial.Analysis

private lemma densitySixFifths_ofReal : ENNReal.ofReal (6 / 5 : ℝ) = (6 / 5 : ENNReal) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num
private local instance densityFactThree : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
private local instance densityFactSixFifths : Fact (1 ≤ (6 / 5 : ENNReal)) := ⟨by
  rw [← densitySixFifths_ofReal]
  simpa only [ENNReal.ofReal_one] using
    ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 6 / 5 by norm_num)⟩

/-- The source coefficient J=C_S^(3/2), expressed without a fractional
power in estimates to keep its positive factors explicit. -/
def pekarDensityMapConstant : ℝ := (4 / Real.sqrt 3) * Real.sqrt (4 / Real.sqrt 3)

lemma pekarDensityMapConstant_pos : 0 < pekarDensityMapConstant := by
  unfold pekarDensityMapConstant
  positivity

lemma pekarDensityMapConstant_eq_rpow :
    pekarDensityMapConstant = (4 / Real.sqrt 3) ^ (3 / 2 : ℝ) := by
  have hp : 0 < (4 / Real.sqrt 3 : ℝ) := by positivity
  unfold pekarDensityMapConstant
  calc
    _ = (4 / Real.sqrt 3) ^ (1 : ℝ) * (4 / Real.sqrt 3) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_one, Real.sqrt_eq_rpow (4 / Real.sqrt 3)]
    _ = (4 / Real.sqrt 3) ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hp _ _).symm
    _ = _ := by norm_num

lemma sobolevCrossDensity_add_sub_ae (u v : SobolevWeakSpace 1) :
    sobolevCrossDensity (u + v) (u - v) =ᵐ[volume]
      (fun x => sobolevCoulombDensity u x - sobolevCoulombDensity v x) := by
  filter_upwards [Lp.coeFn_add (u.val (SobolevMultiIndex.zero 1)) (v.val (SobolevMultiIndex.zero 1)),
    Lp.coeFn_sub (u.val (SobolevMultiIndex.zero 1)) (v.val (SobolevMultiIndex.zero 1))]
      with x ha hs
  change (u + v).val (SobolevMultiIndex.zero 1) x =
    u.val (SobolevMultiIndex.zero 1) x + v.val (SobolevMultiIndex.zero 1) x at ha
  change (u - v).val (SobolevMultiIndex.zero 1) x =
    u.val (SobolevMultiIndex.zero 1) x - v.val (SobolevMultiIndex.zero 1) x at hs
  unfold sobolevCrossDensity sobolevCoulombDensity
  rw [ha, hs]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- The signed density difference is the genuine cross density of the sum
and difference, with the same canonical Riesz operator. -/
lemma pekarDensityField_sub_eq_cross (u v : SobolevWeakSpace 1) :
    pekarDensityField u - pekarDensityField v = sobolevCrossDensityField (u + v) (u - v) := by
  let hu := (sobolevCoulombDensity_memLp_sixFifths u).ofReal (K := ℂ)
  let hv := (sobolevCoulombDensity_memLp_sixFifths v).ofReal (K := ℂ)
  let hc := (sobolevCrossDensity_memLp_sixFifths (u + v) (u - v)).ofReal (K := ℂ)
  let U := hu.toLp (fun x => (sobolevCoulombDensity u x : ℂ))
  let V := hv.toLp (fun x => (sobolevCoulombDensity v x : ℂ))
  let C := hc.toLp (fun x => (sobolevCrossDensity (u + v) (u - v) x : ℂ))
  have he : C = U - V := by
    apply Lp.ext
    filter_upwards [hc.coeFn_toLp, hu.coeFn_toLp, hv.coeFn_toLp, Lp.coeFn_sub U V,
      sobolevCrossDensity_add_sub_ae u v] with x hcx hux hvx hsub hx
    change C x = (U - V) x
    change (U - V) x = U x - V x at hsub
    change C x = (sobolevCrossDensity (u + v) (u - v) x : ℂ) at hcx
    change U x = (sobolevCoulombDensity u x : ℂ) at hux
    change V x = (sobolevCoulombDensity v x : ℂ) at hvx
    change sobolevCrossDensity (u + v) (u - v) x =
      sobolevCoulombDensity u x - sobolevCoulombDensity v x at hx
    rw [hsub, hcx, hux, hvx, hx, Complex.ofReal_sub]
  change rieszDualSobolevOperator U - rieszDualSobolevOperator V = rieszDualSobolevOperator C
  exact (rieszDualSobolevOperator.map_sub U V).symm.trans (congrArg rieszDualSobolevOperator he.symm)

/-- Exact source density-map estimate, valid in particular on normalized
H¹-bounded sets. The final error is the original zeroth L² error. -/
theorem pekarDensityField_sub_norm_le (u v : SobolevWeakSpace 1) :
    ‖pekarDensityField u - pekarDensityField v‖ ≤
      pekarDensityMapConstant * (‖u‖ + ‖v‖) *
        ‖u.val (SobolevMultiIndex.zero 1) - v.val (SobolevMultiIndex.zero 1)‖ := by
  rw [pekarDensityField_sub_eq_cross]
  have hzero : (u - v).val (SobolevMultiIndex.zero 1) =
      u.val (SobolevMultiIndex.zero 1) - v.val (SobolevMultiIndex.zero 1) := rfl
  calc
    _ ≤ (4 / Real.sqrt 3) * ‖sobolevToLpThree (u + v)‖ * ‖(u - v).val (SobolevMultiIndex.zero 1)‖ :=
      sobolevCrossDensityField_norm_le_three_two (u + v) (u - v)
    _ ≤ (4 / Real.sqrt 3) * (Real.sqrt (4 / Real.sqrt 3) * ‖u + v‖) *
        ‖(u - v).val (SobolevMultiIndex.zero 1)‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sobolevToLpThree_norm_le (u + v)) (by positivity)) (norm_nonneg _)
    _ ≤ (4 / Real.sqrt 3) * (Real.sqrt (4 / Real.sqrt 3) * (‖u‖ + ‖v‖)) *
        ‖(u - v).val (SobolevMultiIndex.zero 1)‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_add_le u v) (Real.sqrt_nonneg _)) (by positivity)
    _ = _ := by rw [hzero]; unfold pekarDensityMapConstant; ring

/-- The uniform local L² Lipschitz coefficient on an H¹ ball. No orbit
parameters or coupling constants occur in this coefficient. -/
theorem pekarDensityField_sub_norm_le_of_norm_le {B : ℝ} (u v : SobolevWeakSpace 1)
    (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ‖pekarDensityField u - pekarDensityField v‖ ≤
      (2 * pekarDensityMapConstant * B) *
        ‖u.val (SobolevMultiIndex.zero 1) - v.val (SobolevMultiIndex.zero 1)‖ := by
  apply (pekarDensityField_sub_norm_le u v).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hm := mul_le_mul_of_nonneg_left (add_le_add hu hv) pekarDensityMapConstant_pos.le
  nlinarith

end Spatial.Analysis
