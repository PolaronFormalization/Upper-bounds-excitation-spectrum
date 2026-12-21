import StrongCoupling.Spatial.Basic
import ExcitationUpperBound.Analysis.PolynomialExponentialBound
noncomputable section
namespace Spatial.Analysis

theorem graded_tail_of_global_and_large_bound
    (f : Spatial.EuclideanSpace3 → ℝ) (d : ℕ)
    (G P Q a : ℝ) (hG : 0 ≤ G) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (ha : 0 < a)
    (hglobal : ∀ y, |f y| ≤ G)
    (hlarge : ∀ y, 4 ≤ ‖y‖ → |f y| ≤ P/‖y‖^d+Q*Real.exp (-a*‖y‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |f y| ≤ C/(1+‖y‖)^d := by
  obtain ⟨M,hM,hMb⟩ := polynomial_exp_neg_uniform_bound d a ha
  let C : ℝ := 5^d*G+2^d*(P+Q*M)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro y
  apply (le_div_iff₀ (pow_pos (by positivity : 0 < 1+‖y‖) d)).mpr
  by_cases hy : ‖y‖ ≤ 4
  · have hp : (1+‖y‖)^d ≤ (5:ℝ)^d := pow_le_pow_left₀ (by positivity) (by linarith only [hy]) d
    have hb := mul_le_mul (hglobal y) hp (by positivity : 0 ≤ (1+‖y‖)^d) hG
    dsimp only [C]
    nlinarith only [hb,show 0 ≤ (2:ℝ)^d*(P+Q*M) by positivity]
  · have hyr : 4 ≤ ‖y‖ := (lt_of_not_ge hy).le
    have hr : 0 < ‖y‖ := by linarith only [hyr]
    have hpow : 0 < ‖y‖^d := pow_pos hr d
    have hscaled := mul_le_mul_of_nonneg_right (hlarge y hyr) hpow.le
    rw [add_mul,div_mul_cancel₀ P (ne_of_gt hpow)] at hscaled
    have hexp := mul_le_mul_of_nonneg_left (hMb ‖y‖ (by linarith only [hyr])) hQ
    have hmain : |f y| * ‖y‖^d ≤ P+Q*M := by nlinarith only [hscaled,hexp]
    have hp : (1+‖y‖)^d ≤ (2*‖y‖)^d :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hyr]) d
    rw [mul_pow] at hp
    have hb := (mul_le_mul_of_nonneg_left hp (abs_nonneg (f y))).trans
      (show |f y| * ((2:ℝ)^d*‖y‖^d) ≤ (2:ℝ)^d*(P+Q*M) by
        nlinarith only [mul_le_mul_of_nonneg_left hmain (show 0 ≤ (2:ℝ)^d by positivity)])
    dsimp only [C]
    nlinarith only [hb,show 0 ≤ (5:ℝ)^d*G by positivity]

end Spatial.Analysis
