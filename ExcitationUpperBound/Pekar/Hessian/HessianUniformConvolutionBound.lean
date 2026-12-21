import ExcitationUpperBound.Analysis.Sobolev.SobolevWeightIntegral
import ExcitationUpperBound.Analysis.Radial.RadialPowerIntegrals

/-! A uniform scalar convolution bound used in the response trace estimate.
Only the actual spatial integral is considered here, without a Fourier representation. -/
noncomputable section
open MeasureTheory Filter Set Metric
namespace Spatial.Analysis

/-- The singular convolution is genuinely integrable at every shift and
bounded by one finite universal constant. -/
theorem exists_hessian_uniform_convolution_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Spatial.EuclideanSpace3,
      Integrable (fun q : Spatial.EuclideanSpace3 =>
        1 / ((1 + ‖q + k‖ ^ 2) * ‖q‖ ^ 2)) volume ∧
      (∫ q : Spatial.EuclideanSpace3, 1 / ((1 + ‖q + k‖ ^ 2) * ‖q‖ ^ 2)) ≤ C := by
  obtain ⟨Cn, hCn, hn⟩ := interior_power_integrable_bound 2 (by norm_num) (by norm_num)
  obtain ⟨Cf, hCf, hf⟩ := exterior_power_integrable_bound 4 (by norm_num)
  refine ⟨Cn + (1 / 2 : ℝ) * (Real.pi ^ 2 + 2 * Cf), by positivity, ?_⟩
  intro k
  let a : Spatial.EuclideanSpace3 → ℝ := fun q => (1 + ‖q + k‖ ^ 2)⁻¹
  let b : Spatial.EuclideanSpace3 → ℝ := fun q => (‖q‖⁻¹) ^ 2
  let s : Set Spatial.EuclideanSpace3 := ball 0 1
  have ha0 (q) : 0 ≤ a q := inv_nonneg.mpr (by positivity)
  have hb0 (q) : 0 ≤ b q := sq_nonneg _
  have ha1 (q) : a q ≤ 1 := by
    have hh : (1 : ℝ) ≤ 1 + ‖q + k‖ ^ 2 := by nlinarith [sq_nonneg ‖q + k‖]
    simpa only [inv_one] using inv_anti₀ (by norm_num : (0 : ℝ) < 1) hh
  have hca : Continuous a :=
    (continuous_const.add ((continuous_id.add continuous_const).norm.pow 2)).inv₀
      (fun q : Spatial.EuclideanSpace3 => by change 1 + ‖q + k‖ ^ 2 ≠ 0; positivity)
  have hmb : Measurable b := measurable_norm.fun_inv.pow_const 2
  have hm : AEStronglyMeasurable (fun q => a q * b q)
      (volume : Measure Spatial.EuclideanSpace3) :=
    (hca.measurable.mul hmb).aestronglyMeasurable
  have hpow2 (q : Spatial.EuclideanSpace3) : ‖q‖ ^ (-(2 : ℝ)) = b q := by
    norm_num [b, inv_pow]
  have hpow4 (q : Spatial.EuclideanSpace3) : ‖q‖ ^ (-(4 : ℝ)) = b q ^ 2 := by
    norm_num [b, inv_pow, pow_mul]
    <;> ring
  have hbnear : IntegrableOn b s volume :=
    ((hn 1 (by norm_num)).1).congr (Eventually.of_forall hpow2)
  have hbnearMass : (∫ q : Spatial.EuclideanSpace3 in s, b q) ≤ Cn := by
    have hh := (hn 1 (by norm_num)).2
    rw [show (fun q : Spatial.EuclideanSpace3 => ‖q‖ ^ (-(2 : ℝ))) = b from funext hpow2] at hh
    simpa only [Real.one_rpow, mul_one] using hh
  have hnear : IntegrableOn (fun q => a q * b q) s volume := by
    apply hbnear.mono' hm.restrict
    exact Eventually.of_forall (fun q => by
      rw [Real.norm_of_nonneg (mul_nonneg (ha0 q) (hb0 q))]
      exact (mul_le_mul_of_nonneg_right (ha1 q) (hb0 q)).trans_eq (one_mul _))
  have hnearBound : (∫ q : Spatial.EuclideanSpace3 in s, a q * b q) ≤ Cn := by
    apply (integral_mono_ae hnear hbnear ?_).trans hbnearMass
    exact Eventually.of_forall (fun q =>
      (mul_le_mul_of_nonneg_right (ha1 q) (hb0 q)).trans_eq (one_mul _))
  have ha2 : Integrable (fun q => a q ^ 2) (volume : Measure Spatial.EuclideanSpace3) := by
    have hh := (measurePreserving_add_right (volume : Measure Spatial.EuclideanSpace3) k).integrable_comp_of_integrable
      integrable_inverseQuadraticWeightSq
    simpa only [a, Function.comp_def, inv_pow] using hh
  have ha2Mass : (∫ q : Spatial.EuclideanSpace3, a q ^ 2) = Real.pi ^ 2 := by
    have hh := (integral_add_right_eq_self
      (fun q : Spatial.EuclideanSpace3 => ((1 + ‖q‖ ^ 2) ^ 2)⁻¹) k).trans
        integral_inverseQuadraticWeightSq
    simpa only [a, inv_pow] using hh
  have hsub : sᶜ ⊆ {q : Spatial.EuclideanSpace3 | (1 / 2 : ℝ) < ‖q‖} := by
    intro q hq
    have hh : 1 ≤ ‖q‖ := le_of_not_gt (fun h => hq (mem_ball_zero_iff.mpr h))
    change (1 / 2 : ℝ) < ‖q‖
    linarith
  have ht4 := hf (1 / 2) (by norm_num)
  have hbfar : IntegrableOn (fun q => b q ^ 2) sᶜ volume :=
    (ht4.1.mono_set hsub).congr (Eventually.of_forall hpow4)
  have hbfarMass : (∫ q : Spatial.EuclideanSpace3 in sᶜ, b q ^ 2) ≤ 2 * Cf := by
    have hh := setIntegral_mono_set ht4.1
      (Eventually.of_forall (fun q => Real.rpow_nonneg (norm_nonneg q) (-(4 : ℝ))))
      (Eventually.of_forall hsub)
    have hr : (1 / 2 : ℝ) ^ (3 - (4 : ℝ)) = 2 := by norm_num
    have hbnd := ht4.2
    rw [hr] at hbnd
    have heq : (fun q : Spatial.EuclideanSpace3 => ‖q‖ ^ (-(4 : ℝ))) =
        (fun q => b q ^ 2) := funext hpow4
    rw [heq] at hh hbnd
    exact hh.trans (by simpa only [mul_comm Cf] using hbnd)
  have hmajor : IntegrableOn (fun q => (1 / 2 : ℝ) * (a q ^ 2 + b q ^ 2)) sᶜ volume :=
    (ha2.restrict.add hbfar).const_mul _
  have hyoung (q : Spatial.EuclideanSpace3) : a q * b q ≤ (1 / 2 : ℝ) * (a q ^ 2 + b q ^ 2) := by
    nlinarith [sq_nonneg (a q - b q)]
  have hfar : IntegrableOn (fun q => a q * b q) sᶜ volume := by
    apply hmajor.mono' hm.restrict
    exact Eventually.of_forall (fun q => by
      rw [Real.norm_of_nonneg (mul_nonneg (ha0 q) (hb0 q))]
      exact hyoung q)
  have hfarBound : (∫ q : Spatial.EuclideanSpace3 in sᶜ, a q * b q) ≤
      (1 / 2 : ℝ) * (Real.pi ^ 2 + 2 * Cf) := by
    have hh := integral_mono_ae hfar hmajor (Eventually.of_forall hyoung)
    rw [integral_const_mul, integral_add ha2.restrict hbfar] at hh
    have hmass := setIntegral_le_integral (s := sᶜ) ha2
      (Eventually.of_forall (fun q => sq_nonneg (a q)))
    rw [ha2Mass] at hmass
    nlinarith
  have hi : Integrable (fun q => a q * b q) volume := by
    simpa only [union_compl_self, integrableOn_univ] using hnear.union hfar
  have hsum := integral_add_compl (s := s) measurableSet_ball hi
  have hbound : (∫ q : Spatial.EuclideanSpace3, a q * b q) ≤
      Cn + (1 / 2 : ℝ) * (Real.pi ^ 2 + 2 * Cf) := by
    rw [← hsum]
    exact add_le_add hnearBound hfarBound
  have heq : (fun q : Spatial.EuclideanSpace3 => 1 / ((1 + ‖q + k‖ ^ 2) * ‖q‖ ^ 2)) =
      (fun q => a q * b q) := by
    funext q
    simp only [a, b, one_div, mul_inv, inv_pow]
  rw [heq]
  exact ⟨hi, hbound⟩

end Spatial.Analysis
