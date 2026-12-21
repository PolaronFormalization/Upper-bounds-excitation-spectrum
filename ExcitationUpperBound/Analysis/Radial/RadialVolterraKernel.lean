import ExcitationUpperBound.Pekar.Radial.RadialStrictDecrease
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The exact positive Volterra kernel and its finite-interval bounds from
`lem:v4-volterra`. No uniqueness or differential equation is assumed. -/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Spatial.Analysis

def radialVolterraKernel (r s : ℝ) : ℝ := s * (1 - s / r)

def radialVolterraPotential (q : ℝ → ℝ) (r : ℝ) : ℝ :=
  4 * Real.pi * ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * q s ^ 2

lemma radialVolterraPotential_zero (q : ℝ → ℝ) : radialVolterraPotential q 0 = 0 := by
  simp [radialVolterraPotential]

lemma radialVolterraKernel_nonneg {r s : ℝ} (hr : 0 < r) (hs : s ∈ Icc 0 r) :
    0 ≤ radialVolterraKernel r s := by
  exact mul_nonneg hs.1 (sub_nonneg.mpr ((div_le_one hr).mpr hs.2))

lemma radialVolterraKernel_pos {r s : ℝ} (hr : 0 < r) (hs : s ∈ Ioo 0 r) :
    0 < radialVolterraKernel r s :=
  mul_pos hs.1 (sub_pos.mpr ((div_lt_one hr).mpr hs.2))

lemma integral_radialVolterraKernel {r : ℝ} (hr : 0 ≤ r) :
    (∫ s in (0 : ℝ)..r, radialVolterraKernel r s) = r ^ 2 / 6 := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    simp
  have hf : radialVolterraKernel r = (fun s : ℝ => s) - (fun s => s ^ 2 / r) := by
    funext s
    unfold radialVolterraKernel
    simp only [Pi.sub_apply]
    ring
  have hi := intervalIntegral.integral_sub
    (continuous_id.intervalIntegrable (μ := (volume : Measure ℝ)) 0 r)
    (((continuous_id.pow 2).div_const r).intervalIntegrable (μ := (volume : Measure ℝ)) 0 r)
  simp only [Pi.pow_apply, id_eq] at hi
  rw [hf]
  change (∫ s in (0 : ℝ)..r, s - s ^ 2 / r) = r ^ 2 / 6
  rw [hi, intervalIntegral.integral_div, integral_id, integral_pow]
  norm_num
  field_simp [hp.ne']
  <;> ring

lemma radialVolterraPotential_nonneg (q : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ radialVolterraPotential q r := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    simp [radialVolterraPotential_zero]
  apply mul_nonneg (by positivity)
  exact intervalIntegral.integral_nonneg hp.le
    (fun s hs => mul_nonneg (radialVolterraKernel_nonneg hp hs) (sq_nonneg _))

lemma radialVolterraPotential_le (q : ℝ → ℝ) (hq : Continuous q)
    {r B : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hb : ∀ s ∈ Icc 0 r, |q s| ≤ B) :
    radialVolterraPotential q r ≤ (2 * Real.pi / 3) * r ^ 2 * B ^ 2 := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    simp [radialVolterraPotential_zero]
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  have hfi : IntervalIntegrable (fun s : ℝ => radialVolterraKernel r s * q s ^ 2) volume 0 r :=
    (hk.mul (hq.pow 2)).intervalIntegrable 0 r
  have hgi : IntervalIntegrable (fun s : ℝ => radialVolterraKernel r s * B ^ 2) volume 0 r :=
    (hk.mul continuous_const).intervalIntegrable 0 r
  have hsq (s : ℝ) (hs : s ∈ Icc 0 r) : q s ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (q s)]
    exact (sq_le_sq₀ (abs_nonneg _) hB).mpr (hb s hs)
  have hi : (∫ s in (0 : ℝ)..r, radialVolterraKernel r s * q s ^ 2) ≤
      ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * B ^ 2 :=
    intervalIntegral.integral_mono_on hp.le hfi hgi (fun s hs =>
      mul_le_mul_of_nonneg_left (hsq s hs) (radialVolterraKernel_nonneg hp hs))
  unfold radialVolterraPotential
  calc
    _ ≤ 4 * Real.pi * ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * B ^ 2 :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, integral_radialVolterraKernel hp.le]
      ring

lemma radialVolterraPotential_sub (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q)
    (r : ℝ) :
    radialVolterraPotential p r - radialVolterraPotential q r =
      4 * Real.pi * ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * (p s ^ 2 - q s ^ 2) := by
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  unfold radialVolterraPotential
  rw [← mul_sub]
  congr 1
  have hi := intervalIntegral.integral_sub
    ((hk.mul (hp.pow 2)).intervalIntegrable (μ := (volume : Measure ℝ)) 0 r)
    ((hk.mul (hq.pow 2)).intervalIntegrable (μ := (volume : Measure ℝ)) 0 r)
  simp only [Pi.mul_apply, Pi.pow_apply] at hi
  rw [← hi]
  apply intervalIntegral.integral_congr
  intro s hs
  ring

lemma abs_radialVolterraPotential_sub_le (p q : ℝ → ℝ)
    (hp : Continuous p) (hq : Continuous q) {r B D : ℝ}
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ s ∈ Icc 0 r, |p s| ≤ B ∧ |q s| ≤ B)
    (hd : ∀ s ∈ Icc 0 r, |p s - q s| ≤ D) :
    |radialVolterraPotential p r - radialVolterraPotential q r| ≤
      (4 * Real.pi / 3) * r ^ 2 * B * D := by
  rcases hr.eq_or_lt with he | hrp
  · subst r
    simp [radialVolterraPotential_zero]
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  have hdiff (s : ℝ) (hs : s ∈ Icc 0 r) : |p s ^ 2 - q s ^ 2| ≤ 2 * B * D := by
    have hsum : |p s + q s| ≤ 2 * B :=
      (abs_add_le _ _).trans (by linarith [(hb s hs).1, (hb s hs).2])
    calc
      _ = |p s - q s| * |p s + q s| := by rw [← abs_mul]; congr 1; ring
      _ ≤ D * (2 * B) := mul_le_mul (hd s hs) hsum (abs_nonneg _) hD
      _ = _ := by ring
  rw [radialVolterraPotential_sub p q hp hq, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  have hi := intervalIntegral.abs_integral_le_integral_abs (μ := (volume : Measure ℝ))
    (f := fun s => radialVolterraKernel r s * (p s ^ 2 - q s ^ 2)) hrp.le
  have hm := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) hrp.le
    ((hk.mul ((hp.pow 2).sub (hq.pow 2))).abs.intervalIntegrable 0 r)
    ((hk.mul continuous_const).intervalIntegrable 0 r) (fun s hs => by
      change |radialVolterraKernel r s * (p s ^ 2 - q s ^ 2)| ≤
        radialVolterraKernel r s * (2 * B * D)
      rw [abs_mul, abs_of_nonneg (radialVolterraKernel_nonneg hrp hs)]
      exact mul_le_mul_of_nonneg_left (hdiff s hs) (radialVolterraKernel_nonneg hrp hs))
  calc
    _ ≤ 4 * Real.pi * ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * (2 * B * D) :=
      mul_le_mul_of_nonneg_left (hi.trans hm) (by positivity)
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, integral_radialVolterraKernel hrp.le]
      ring

lemma radialVolterraPotential_lt (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q)
    {r : ℝ} (hr : 0 < r) (hqp : ∀ s ∈ Ioo 0 r, 0 < q s ∧ q s < p s) :
    radialVolterraPotential q r < radialVolterraPotential p r := by
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  have hi : 0 < ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * (p s ^ 2 - q s ^ 2) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hk.mul ((hp.pow 2).sub (hq.pow 2))).intervalIntegrable 0 r)
    · intro s hs
      apply mul_pos (radialVolterraKernel_pos hr hs)
      change 0 < p s ^ 2 - q s ^ 2
      have ht := mul_pos (hqp s hs).1 (sub_pos.mpr (hqp s hs).2)
      nlinarith [sq_nonneg (p s - q s)]
    · exact hr
  have ht := mul_pos (by positivity : 0 < 4 * Real.pi) hi
  rw [← radialVolterraPotential_sub p q hp hq] at ht
  exact sub_pos.mp ht

end Spatial.Analysis
