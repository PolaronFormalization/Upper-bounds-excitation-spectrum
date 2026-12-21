import ExcitationUpperBound.Pekar.NearDensityTransfer
import ExcitationUpperBound.Analysis.Riesz.RieszKernelWordDecay
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

theorem pekarNearDensity_word_bound (w : List (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ y : Spatial.EuclideanSpace3, 4*R ≤ ‖y‖ →
      |∫ x, rieszKernelOne (y-x)*coordinateWordDerivative w (pekarNearDensity R) x| ≤ C/‖y‖^(2+w.length) := by
  obtain ⟨K,hK,hkernel⟩ := rieszKernelOne_word_decay w.reverse
  let d : ℕ := 2+w.length
  let C : ℝ := (2:ℝ)^d*K
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro R hR y hy
  have hyn : 0 < ‖y‖ := by linarith only [hR,hy]
  rw [(pekarNearDensity_word_transfer R hR y hy w).2.2]
  let M : ℝ := K/(‖y‖/2)^d
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hb (x : Spatial.EuclideanSpace3) :
      ‖coordinateWordDerivative w.reverse rieszKernelOne (y-x)*pekarNearDensity R x‖ ≤ M*pekarNearDensity R x := by
    by_cases hx : pekarNearDensity R x=0
    · rw [hx,mul_zero,norm_zero,mul_zero]
    · have hxs := pekarNearDensity_support R hR (subset_tsupport _ hx)
      have hxn : ‖x‖ ≤ 2*R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hxs
      have ht : ‖y‖ ≤ ‖y-x‖+‖x‖ := by
        calc
          _ = ‖(y-x)+x‖ := congrArg norm (sub_add_cancel y x).symm
          _ ≤ _ := norm_add_le _ _
      have hd : ‖y‖/2 ≤ ‖y-x‖ := by linarith only [hy,hxn,ht]
      have hz : y-x ≠ 0 := norm_pos_iff.mp ((half_pos hyn).trans_le hd)
      have hk := hkernel (y-x) hz
      rw [List.length_reverse] at hk
      have hp : (‖y‖/2)^d ≤ ‖y-x‖^d := pow_le_pow_left₀ (half_pos hyn).le hd d
      have hc : K/‖y-x‖^d ≤ M := div_le_div_of_nonneg_left hK (pow_pos (half_pos hyn) d) hp
      rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (pekarNearDensity_nonneg R x)]
      exact mul_le_mul_of_nonneg_right (hk.trans hc) (pekarNearDensity_nonneg R x)
  have hv := norm_integral_le_of_norm_le ((integrable_pekarNearDensity R hR).const_mul M) (Eventually.of_forall hb)
  rw [integral_const_mul] at hv
  have hv' := hv.trans ((mul_le_mul_of_nonneg_left (integral_pekarNearDensity_le_one R hR) hM).trans_eq (mul_one _))
  have he : M=C/‖y‖^d := by
    dsimp only [M,C]
    rw [div_pow,div_div_eq_mul_div]
    ring
  rw [he] at hv'
  simpa only [Real.norm_eq_abs] using hv'

end Spatial.Analysis
