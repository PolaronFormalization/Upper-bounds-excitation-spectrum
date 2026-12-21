import ExcitationUpperBound.Analysis.Sobolev.SobolevModulus
import ExcitationUpperBound.Analysis.Sobolev.SobolevZeroSet
import Mathlib.Basic.Real.Sign

/-! Absolute value and positive/negative parts in the original real weak H¹
graph. The zero-set theorem supplies the derivative values on the interface. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma modulusDifferential_real (z w : ℂ) (hz : z.im = 0) (hw : w.im = 0) :
    modulusDifferential z w = (Real.sign z.re : ℂ) * w := by
  have hscalar (r s : ℝ) : r * s / |r| = Real.sign r * s := by
    rcases lt_trichotomy r 0 with hn | he | hp
    · rw [abs_of_neg hn, Real.sign_of_neg hn]
      field_simp [hn.ne]
      <;> ring
    · subst r
      simp
    · rw [abs_of_pos hp, Real.sign_of_pos hp]
      field_simp [hp.ne']
      <;> ring
  have hz' : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
  have hw' : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hw]
  by_cases h0 : z = 0
  · simp [modulusDifferential, h0]
  · have hr : z.re ≠ 0 := by intro h; apply h0; rw [hz', h]; rfl
    rw [modulusDifferential, if_neg h0]
    have hn : (star z * w).re = z.re * w.re := by rw [hz', hw']; simp
    have hnorm : ‖z‖ = |z.re| := by
      rw [hz', Complex.norm_real, Real.norm_eq_abs]
      simp only [Complex.ofReal_re]
    rw [hn, hnorm, hscalar, Complex.ofReal_mul]
    exact congrArg (fun a : ℂ => (Real.sign z.re : ℂ) * a) hw'.symm

/-- The accepted actual modulus chosen on the existing real input graph. -/
def sobolevRealAbs (f : SobolevRealWeakSpace 1) : SobolevRealWeakSpace 1 :=
  (exists_sobolev_modulus (SobolevRealWeakSpace.toComplex f)).choose

lemma sobolevRealAbs_zeroth_ae (f : SobolevRealWeakSpace 1) :
    (sobolevRealAbs f).val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => ((|((f.val (SobolevMultiIndex.zero 1)) x).re| : ℝ) : ℂ)) := by
  have hv := (exists_sobolev_modulus (SobolevRealWeakSpace.toComplex f)).choose_spec.1
  filter_upwards [hv, SobolevRealWeakSpace.coordinate_ae_real f (SobolevMultiIndex.zero 1)] with x hx hr
  change (sobolevRealAbs f).val (SobolevMultiIndex.zero 1) x =
    (‖f.val (SobolevMultiIndex.zero 1) x‖ : ℂ) at hx
  rw [hx]
  have he : f.val (SobolevMultiIndex.zero 1) x = ((f.val (SobolevMultiIndex.zero 1) x).re : ℂ) := by
    apply Complex.ext <;> simp [hr]
  change (‖f.val (SobolevMultiIndex.zero 1) x‖ : ℂ) = _
  rw [he]
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]

lemma sobolevRealAbs_first_ae (f : SobolevRealWeakSpace 1) (j : Fin 3) :
    (sobolevRealAbs f).val (sobolevFirstIndex j) =ᵐ[volume]
      (fun x => (Real.sign (f.val (SobolevMultiIndex.zero 1) x).re : ℂ) *
        f.val (sobolevFirstIndex j) x) := by
  have hv := (exists_sobolev_modulus (SobolevRealWeakSpace.toComplex f)).choose_spec.2.1 j
  filter_upwards [hv, SobolevRealWeakSpace.coordinate_ae_real f (SobolevMultiIndex.zero 1),
    SobolevRealWeakSpace.coordinate_ae_real f (sobolevFirstIndex j)] with x hx hr hd
  exact hx.trans (modulusDifferential_real _ _ hr hd)

/-- Positive part, as an operation on the actual real graph. -/
def sobolevPositivePart (f : SobolevRealWeakSpace 1) : SobolevRealWeakSpace 1 :=
  (1 / 2 : ℝ) • (f + sobolevRealAbs f)

/-- Negative part is nonnegative and satisfies f=f⁺−f⁻. -/
def sobolevNegativePart (f : SobolevRealWeakSpace 1) : SobolevRealWeakSpace 1 :=
  (1 / 2 : ℝ) • (sobolevRealAbs f - f)

private lemma half_add_ae (a b : Spatial.OnePhonon) :
    ((1 / 2 : ℝ) • (a + b) : Spatial.OnePhonon) =ᵐ[volume]
      (fun x => (1 / 2 : ℝ) • (a x + b x)) := by
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (a + b), Lp.coeFn_add a b] with x hs ha
  simp only [Pi.smul_apply, Pi.add_apply] at hs ha
  rw [hs, ha]

private lemma half_sub_ae (a b : Spatial.OnePhonon) :
    ((1 / 2 : ℝ) • (a - b) : Spatial.OnePhonon) =ᵐ[volume]
      (fun x => (1 / 2 : ℝ) • (a x - b x)) := by
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (a - b), Lp.coeFn_sub a b] with x hs ha
  simp only [Pi.smul_apply, Pi.sub_apply] at hs ha
  rw [hs, ha]

private lemma half_add_abs (r : ℝ) :
    (1 / 2 : ℝ) • ((r : ℂ) + ((|r| : ℝ) : ℂ)) = ((max r 0 : ℝ) : ℂ) := by
  rw [Complex.real_smul, ← Complex.ofReal_add, ← Complex.ofReal_mul]
  congr 1
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr, max_eq_left hr]
    ring
  · rw [abs_of_neg (lt_of_not_ge hr), max_eq_right (le_of_lt (lt_of_not_ge hr))]
    ring

lemma sobolevPositivePart_zeroth_ae (f : SobolevRealWeakSpace 1) :
    (sobolevPositivePart f).val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => ((max (f.val (SobolevMultiIndex.zero 1) x).re 0 : ℝ) : ℂ)) := by
  have hs := half_add_ae (f.val (SobolevMultiIndex.zero 1)) ((sobolevRealAbs f).val (SobolevMultiIndex.zero 1))
  filter_upwards [hs, sobolevRealAbs_zeroth_ae f,
    SobolevRealWeakSpace.coordinate_ae_real f (SobolevMultiIndex.zero 1)] with x hx ha hr
  change ((1 / 2 : ℝ) • (f.val (SobolevMultiIndex.zero 1) +
    (sobolevRealAbs f).val (SobolevMultiIndex.zero 1))) x = _
  rw [hx, ha]
  have he : f.val (SobolevMultiIndex.zero 1) x = ((f.val (SobolevMultiIndex.zero 1) x).re : ℂ) := by
    apply Complex.ext <;> simp [hr]
  rw [he]
  exact half_add_abs _

lemma sobolevNegativePart_zeroth_ae (f : SobolevRealWeakSpace 1) :
    (sobolevNegativePart f).val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => ((max (-(f.val (SobolevMultiIndex.zero 1) x).re) 0 : ℝ) : ℂ)) := by
  have hs := half_sub_ae ((sobolevRealAbs f).val (SobolevMultiIndex.zero 1)) (f.val (SobolevMultiIndex.zero 1))
  filter_upwards [hs, sobolevRealAbs_zeroth_ae f,
    SobolevRealWeakSpace.coordinate_ae_real f (SobolevMultiIndex.zero 1)] with x hx ha hr
  change ((1 / 2 : ℝ) • ((sobolevRealAbs f).val (SobolevMultiIndex.zero 1) -
    f.val (SobolevMultiIndex.zero 1))) x = _
  rw [hx, ha]
  have he : f.val (SobolevMultiIndex.zero 1) x = ((f.val (SobolevMultiIndex.zero 1) x).re : ℂ) := by
    apply Complex.ext <;> simp [hr]
  rw [he]
  simpa only [abs_neg, Complex.ofReal_neg, Complex.ofReal_re, sub_eq_add_neg, add_comm] using half_add_abs (-(f.val (SobolevMultiIndex.zero 1) x).re)

private lemma half_add_sign (r : ℝ) (d : ℂ) (hz : r = 0 → d = 0) :
    (1 / 2 : ℝ) • (d + (Real.sign r : ℂ) * d) = if 0 < r then d else 0 := by
  rcases lt_trichotomy r 0 with hn | he | hp
  · rw [Real.sign_of_neg hn, if_neg (not_lt.mpr hn.le)]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, add_neg_cancel, smul_zero]
  · subst r
    simp [hz rfl]
  · rw [Real.sign_of_pos hp, if_pos hp]
    simp only [Complex.ofReal_one, one_mul, Complex.real_smul]
    norm_num
    <;> ring

private lemma half_sub_sign (r : ℝ) (d : ℂ) (hz : r = 0 → d = 0) :
    (1 / 2 : ℝ) • ((Real.sign r : ℂ) * d - d) = if r < 0 then -d else 0 := by
  rcases lt_trichotomy r 0 with hn | he | hp
  · rw [Real.sign_of_neg hn, if_pos hn]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, Complex.real_smul]
    norm_num
    <;> ring
  · subst r
    simp [hz rfl]
  · rw [Real.sign_of_pos hp, if_neg (not_lt.mpr hp.le)]
    simp only [Complex.ofReal_one, one_mul, sub_self, smul_zero]

lemma sobolevPositivePart_first_ae (f : SobolevRealWeakSpace 1) (j : Fin 3) :
    (sobolevPositivePart f).val (sobolevFirstIndex j) =ᵐ[volume]
      (fun x => if 0 < (f.val (SobolevMultiIndex.zero 1) x).re then f.val (sobolevFirstIndex j) x else 0) := by
  have hs := half_add_ae (f.val (sobolevFirstIndex j)) ((sobolevRealAbs f).val (sobolevFirstIndex j))
  filter_upwards [hs, sobolevRealAbs_first_ae f j,
    SobolevRealWeakSpace.coordinate_ae_real f (SobolevMultiIndex.zero 1),
    SobolevRealWeakSpace.first_coordinate_zero_on_zeroSet f j] with x hx ha hr hz
  change ((1 / 2 : ℝ) • (f.val (sobolevFirstIndex j) + (sobolevRealAbs f).val (sobolevFirstIndex j))) x = _
  rw [hx, ha]
  apply half_add_sign
  intro hzero
  apply hz
  apply Complex.ext <;> simp [hzero, hr]

lemma sobolevNegativePart_first_ae (f : SobolevRealWeakSpace 1) (j : Fin 3) :
    (sobolevNegativePart f).val (sobolevFirstIndex j) =ᵐ[volume]
      (fun x => if (f.val (SobolevMultiIndex.zero 1) x).re < 0 then -f.val (sobolevFirstIndex j) x else 0) := by
  have hs := half_sub_ae ((sobolevRealAbs f).val (sobolevFirstIndex j)) (f.val (sobolevFirstIndex j))
  filter_upwards [hs, sobolevRealAbs_first_ae f j,
    SobolevRealWeakSpace.coordinate_ae_real f (SobolevMultiIndex.zero 1),
    SobolevRealWeakSpace.first_coordinate_zero_on_zeroSet f j] with x hx ha hr hz
  change ((1 / 2 : ℝ) • ((sobolevRealAbs f).val (sobolevFirstIndex j) - f.val (sobolevFirstIndex j))) x = _
  rw [hx, ha]
  apply half_sub_sign
  intro hzero
  apply hz
  apply Complex.ext <;> simp [hzero, hr]

end Spatial.Analysis
