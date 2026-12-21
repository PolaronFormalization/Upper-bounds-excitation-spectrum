import ExcitationUpperBound.Analysis.Radial.RadialPowerIntegrals
import ExcitationUpperBound.Analysis.CompactSchwartzTests
import StrongCoupling.Spatial.Analysis.Fourier

/-! The inverse-radius multiplier is square integrable on actual physical
Fourier images of compact tests. The local singularity uses the established
three-dimensional inverse-square moment; infinity uses the actual Schwartz L² norm. -/
noncomputable section
open MeasureTheory Set Metric Filter

namespace SchwartzMap

/-- Multiplying an actual three-dimensional Schwartz function by |x|⁻¹ gives
an actual L² function. The totalized inverse at zero is harmless. -/
theorem memLp_inverse_radius_smul (f : SchwartzMap Spatial.EuclideanSpace3 ℂ) :
    MemLp (fun x => (‖x‖⁻¹ : ℝ) • f x) 2 volume := by
  let C : ℝ := SchwartzMap.seminorm ℝ 0 0 f
  have hf (x : Spatial.EuclideanSpace3) : ‖f x‖ ≤ C := SchwartzMap.norm_le_seminorm ℝ f x
  let H : Spatial.EuclideanSpace3 → ℝ := fun x => ‖(‖x‖⁻¹ : ℝ) • f x‖ ^ 2
  have hm : AEStronglyMeasurable (fun x : Spatial.EuclideanSpace3 => (‖x‖⁻¹ : ℝ) • f x) volume := by
    have hs : AEStronglyMeasurable (fun x : Spatial.EuclideanSpace3 => (‖x‖⁻¹ : ℝ)) volume :=
      measurable_norm.inv.aestronglyMeasurable
    simpa only [Pi.smul_def'] using hs.smul f.continuous.aestronglyMeasurable
  have hHm : AEStronglyMeasurable H volume := by
    change AEStronglyMeasurable (fun x => ‖(‖x‖⁻¹ : ℝ) • f x‖ ^ 2) volume
    exact hm.norm.pow 2
  have he (x : Spatial.EuclideanSpace3) : H x = (‖x‖⁻¹) ^ 2 * ‖f x‖ ^ 2 := by
    change ‖(‖x‖⁻¹ : ℝ) • f x‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), mul_pow]
  obtain ⟨_, _, hlocal⟩ := Spatial.Analysis.interior_power_integrable_bound 2 (by norm_num) (by norm_num)
  have hnear : IntegrableOn H (ball 0 1) volume := by
    apply ((hlocal 1 (by norm_num)).1.const_mul (C ^ 2)).mono' hHm.restrict
    exact Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change H x ≤ C ^ 2 * ‖x‖ ^ (-(2 : ℝ))
      rw [he]
      have hs : ‖f x‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
      have hp : ‖x‖ ^ (-(2 : ℝ)) = (‖x‖⁻¹) ^ 2 := by norm_num [inv_pow]
      rw [hp]
      exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq (mul_comm _ _))
  have hi : Integrable (fun x : Spatial.EuclideanSpace3 => ‖f x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp (f.memLp 2 volume)
  have hfar : IntegrableOn H (ball (0 : Spatial.EuclideanSpace3) 1)ᶜ volume := by
    apply hi.integrableOn.mono' hHm.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hn : 1 ≤ ‖x‖ := le_of_not_gt (fun h => hx (mem_ball_zero_iff.mpr h))
    have hinv : ‖x‖⁻¹ ≤ 1 := by simpa only [inv_one] using inv_anti₀ zero_lt_one hn
    have hs : (‖x‖⁻¹) ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg x)) hinv 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change H x ≤ ‖f x‖ ^ 2
    rw [he]
    exact (mul_le_mul_of_nonneg_right hs (sq_nonneg ‖f x‖)).trans_eq (one_mul _)
  have hH : Integrable H volume := by
    simpa only [union_compl_self, integrableOn_univ] using hnear.union hfar
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hH

end SchwartzMap

namespace Spatial.Analysis

/-- The ordinary physical Fourier integral is used only for the given compact test. -/
lemma memLp_inverse_radius_physicalFourier_test (φ : CompactSchwartzTest) :
    MemLp (fun p => (‖p‖⁻¹ : ℝ) • physicalFourierIntegral φ.val p) 2 volume := by
  have hf := SchwartzMap.memLp_inverse_radius_smul (schwartzPhysicalFourier φ.val)
  have he : (fun p => (‖p‖⁻¹ : ℝ) • schwartzPhysicalFourier φ.val p) =
      (fun p => (‖p‖⁻¹ : ℝ) • physicalFourierIntegral φ.val p) := by
    funext p
    rw [schwartzPhysicalFourier_apply]
  rw [he] at hf
  exact hf

/-- AE transfer to the actual physical unitary image of the compact test's class.
There is no pointwise Fourier-integral assertion for arbitrary L² inputs. -/
lemma memLp_inverse_radius_physicalFourierUnitary_test (φ : CompactSchwartzTest) :
    MemLp (fun p => (‖p‖⁻¹ : ℝ) •
      physicalFourierUnitary (CompactSchwartzTest.toLp 2 φ) p) 2 volume := by
  apply (memLp_inverse_radius_physicalFourier_test φ).ae_eq
  filter_upwards [physicalFourier_schwartz_ae φ.val] with p hp
  exact congrArg (fun z : ℂ => (‖p‖⁻¹ : ℝ) • z) hp.symm

end Spatial.Analysis
