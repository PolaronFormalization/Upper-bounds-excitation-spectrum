import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Elementary estimates for the square-root defect. These give the
one-sided trace comparison without an operator square-root continuity theorem. -/
noncomputable section
namespace Spatial.Analysis

theorem squareRootDefect_nonneg_le {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    0 ≤ 1 - Real.sqrt (1-d) ∧ 1-Real.sqrt (1-d) ≤ d := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr hd1)
  have hn := Real.sqrt_nonneg (1-d)
  have hu : Real.sqrt (1-d) ≤ 1 := by
    rw [Real.sqrt_le_one]
    linarith
  constructor
  · linarith
  · nlinarith

/-- Tangency of the concave square root, expressed as a lower bound on
the defect at an arbitrary second spectral value. -/
theorem squareRootDefect_tangent {d e ν : ℝ} (hd : d ≤ 1)
    (hν : 0 < ν) (hνsq : ν^2 = 1-e) :
    1-ν ≤ 1-Real.sqrt (1-d) + (e-d)/(2*ν) := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr hd)
  have hv : 0 < 2*ν := by positivity
  have hmul : ((e-d)/(2*ν))*(2*ν) = e-d := div_mul_cancel₀ _ hv.ne'
  have h := sq_nonneg (Real.sqrt (1-d)-ν)
  nlinarith

/-- Averaging the scalar tangent bound against a spectral probability
distribution. The response expectation is the only operator input. -/
theorem squareRootDefect_average {I : Type*} (p d : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hpsum : HasSum p 1)
    (hd : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1)
    {a e ν : ℝ} (hdpsum : HasSum (fun i => d i * p i) a)
    (hν : 0 < ν) (hνsq : ν^2 = 1-e) :
    1-ν ≤ (∑' i, (1-Real.sqrt (1-d i))*p i) + (e-a)/(2*ν) := by
  have hqs : Summable (fun i => (1-Real.sqrt (1-d i))*p i) := by
    apply Summable.of_nonneg_of_le
      (fun i => mul_nonneg (squareRootDefect_nonneg_le (hd i) (hd1 i)).1 (hp i))
      (fun i => ?_) hpsum.summable
    calc
      _ ≤ 1 * p i := mul_le_mul_of_nonneg_right
        (by linarith [Real.sqrt_nonneg (1-d i)]) (hp i)
      _ = _ := one_mul _
  have hleft : HasSum (fun i => (1-ν)*p i) (1-ν) := by
    simpa only [mul_one] using hpsum.mul_left (1-ν)
  have herr : HasSum (fun i => (e*p i-d i*p i)/(2*ν)) ((e-a)/(2*ν)) := by
    simpa only [mul_one] using ((hpsum.mul_left e).sub hdpsum).div_const (2*ν)
  apply hasSum_le _ hleft (hqs.hasSum.add herr)
  intro i
  have h := mul_le_mul_of_nonneg_right
    (squareRootDefect_tangent (hd1 i) hν hνsq) (hp i)
  convert h using 1 <;> ring

/-- A square-norm difference controlled by its vector difference. The
free positive parameter permits an L^(-1/2) bound from an L^(-1) squared tail. -/
theorem abs_norm_sq_sub_norm_sq_le {H : Type*} [NormedAddCommGroup H]
    (a b : H) {s : ℝ} (hs : 0 < s) :
    |‖a‖^2-‖b‖^2| ≤ ‖b‖^2/s+(s+1)*‖a-b‖^2 := by
  have ha : ‖a‖ ≤ ‖b‖+‖a-b‖ := by
    simpa only [sub_add_cancel] using (norm_add_le (a-b) b).trans_eq (add_comm _ _)
  have hb : ‖b‖-‖a‖ ≤ ‖a-b‖ := by
    simpa only [norm_sub_rev] using norm_sub_norm_le b a
  have hsquare : ‖a‖^2 ≤ (‖b‖+‖a-b‖)^2 :=
    sq_le_sq₀ (norm_nonneg a) (by positivity) |>.mpr ha
  have hyoung : 2*‖b‖*‖a-b‖ ≤ ‖b‖^2/s+s*‖a-b‖^2 := by
    have hdiv : (‖b‖^2/s)*s = ‖b‖^2 := div_mul_cancel₀ _ hs.ne'
    have hsq := sq_nonneg (‖b‖-s*‖a-b‖)
    apply (mul_le_mul_iff_left₀ hs).mp
    nlinarith
  apply abs_le.mpr
  constructor
  · have hp := mul_nonneg (norm_nonneg b) (sub_nonneg.mpr hb)
    nlinarith [sq_nonneg (‖a‖-‖b‖), sq_nonneg ‖a-b‖]
  · nlinarith

end Spatial.Analysis
