import ExcitationUpperBound.Analysis.LocalCoulombKernel
import ExcitationUpperBound.Analysis.LpTranslations
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Absolute convergence and the exact near/far Coulomb estimate for the same
actual density representative in L¹ and L³. Continuity and decay are separate. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Spatial.Analysis

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private lemma threeHalves_coe : ((3 / 2 : ℝ≥0) : ℝ≥0∞) = (3 / 2 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0)]
  norm_num
private local instance : ENNReal.HolderTriple (3 / 2) 3 1 := by
  constructor
  rw [← threeHalves_coe, ← ENNReal.coe_inv (by norm_num : (3 / 2 : ℝ≥0) ≠ 0)]
  have h3 : ((3 : ℝ≥0) : ℝ≥0∞) = 3 := by norm_num
  rw [← h3, ← ENNReal.coe_inv (by norm_num : (3 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
  norm_num

/-- The actual complex Coulomb integral, with the totalized inverse at its single singularity. -/
def coulombPotential (ρ : Spatial.EuclideanSpace3 → ℂ) (x : Spatial.EuclideanSpace3) : ℂ :=
  ∫ y, (‖x - y‖⁻¹ : ℂ) * ρ y

def farCoulombKernel (R : ℝ) (z : Spatial.EuclideanSpace3) : ℝ :=
  if ‖z‖ < R then 0 else ‖z‖⁻¹

lemma farCoulombKernel_nonneg (R : ℝ) (z : Spatial.EuclideanSpace3) :
    0 ≤ farCoulombKernel R z := by
  unfold farCoulombKernel
  split_ifs <;> positivity

lemma farCoulombKernel_le {R : ℝ} (hR : 0 < R) (z : Spatial.EuclideanSpace3) :
    farCoulombKernel R z ≤ R⁻¹ := by
  unfold farCoulombKernel
  split_ifs with hz
  · positivity
  · exact inv_anti₀ hR (le_of_not_gt hz)

lemma measurable_farCoulombKernel (R : ℝ) : Measurable (farCoulombKernel R) :=
  Measurable.ite (measurableSet_lt measurable_norm measurable_const)
    measurable_const measurable_norm.inv

lemma local_add_farCoulombKernel (R : ℝ) (z : Spatial.EuclideanSpace3) :
    localCoulombKernel R z + farCoulombKernel R z = ‖z‖⁻¹ := by
  by_cases hz : ‖z‖ < R
  · simp only [localCoulombKernel, Set.indicator_of_mem (mem_ball_zero_iff.mpr hz),
      farCoulombKernel, ite_eq_left hz, add_zero]
  · simp only [localCoulombKernel, Set.indicator_of_notMem
      (show z ∉ Metric.ball (0 : Spatial.EuclideanSpace3) R from
        fun h => hz (mem_ball_zero_iff.mp h)), farCoulombKernel, ite_eq_right hz, zero_add]

lemma integrable_nearCoulomb_norm (R : ℝ) (hR : 0 < R)
    {ρ : Spatial.EuclideanSpace3 → ℂ} (hρ : MemLp ρ 3 volume)
    (x : Spatial.EuclideanSpace3) :
    Integrable (fun y => localCoulombKernel R (x - y) * ‖ρ y‖) volume := by
  exact ((memLp_localCoulombKernel R hR).comp_measurePreserving
    (volume.measurePreserving_sub_left x)).integrable_mul hρ.norm

lemma integral_nearCoulomb_norm_le (R : ℝ) (hR : 0 < R)
    {ρ : Spatial.EuclideanSpace3 → ℂ} (hρ : MemLp ρ 3 volume)
    (x : Spatial.EuclideanSpace3) :
    (∫ y, localCoulombKernel R (x - y) * ‖ρ y‖) ≤
      ((8 * Real.pi / 3) ^ (2 / 3 : ℝ) * R) * ‖hρ.toLp ρ‖ := by
  have hK := (memLp_localCoulombKernel R hR).comp_measurePreserving
    (volume.measurePreserving_sub_left x)
  have hh := eLpNorm_smul_le_mul_eLpNorm (p := (3 / 2 : ℝ≥0∞))
    (q := (3 : ℝ≥0∞)) (r := (1 : ℝ≥0∞))
    hK.aestronglyMeasurable hρ.norm.aestronglyMeasurable
  change eLpNorm (fun y => localCoulombKernel R (x - y) * ‖ρ y‖) 1 volume ≤ _ at hh
  have hOne := eLpNorm_one_eq_lintegral_eNorm
    (f := fun y => localCoulombKernel R (x - y) * ‖ρ y‖)
    (hK.aestronglyMeasurable.mul hρ.norm.aestronglyMeasurable)
  rw [hOne, eLpNorm_norm _ hρ.aestronglyMeasurable,
    eLpNorm_comp_measurePreserving (measurable_localCoulombKernel R).aestronglyMeasurable
      (volume.measurePreserving_sub_left x)] at hh
  have he := (eNorm_integral_le_lintegral_eNorm
    (fun y => localCoulombKernel R (x - y) * ‖ρ y‖)).trans hh
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (memLp_localCoulombKernel R hR).eLpNorm_ne_top hρ.eLpNorm_ne_top) he
  have hb : ‖∫ y, localCoulombKernel R (x - y) * ‖ρ y‖‖ ≤
      ((8 * Real.pi / 3) ^ (2 / 3 : ℝ) * R) * ‖hρ.toLp ρ‖ := by
    simpa only [toReal_eNorm, ENNReal.toReal_mul,
      toReal_eLpNorm_localCoulombKernel R hR, Lp.norm_toLp] using ht
  exact (le_abs_self _).trans hb

lemma integrable_farCoulomb_norm (R : ℝ) (hR : 0 < R)
    {ρ : Spatial.EuclideanSpace3 → ℂ} (hρ : MemLp ρ 1 volume)
    (x : Spatial.EuclideanSpace3) :
    Integrable (fun y => farCoulombKernel R (x - y) * ‖ρ y‖) volume := by
  apply (memLp_one_iff_integrable.mp hρ).norm.bdd_mul (c := R⁻¹)
    ((measurable_farCoulombKernel R).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun y => by
    change ‖farCoulombKernel R (x - y)‖ ≤ R⁻¹
    rw [Real.norm_eq_abs, abs_of_nonneg (farCoulombKernel_nonneg R _)]
    exact farCoulombKernel_le hR _)

lemma integral_farCoulomb_norm_le (R : ℝ) (hR : 0 < R)
    {ρ : Spatial.EuclideanSpace3 → ℂ} (hρ : MemLp ρ 1 volume)
    (x : Spatial.EuclideanSpace3) :
    (∫ y, farCoulombKernel R (x - y) * ‖ρ y‖) ≤ R⁻¹ * ‖hρ.toLp ρ‖ := by
  calc
    _ ≤ ∫ y, R⁻¹ * ‖ρ y‖ := integral_mono
      (integrable_farCoulomb_norm R hR hρ x) ((memLp_one_iff_integrable.mp hρ).norm.const_mul _)
      (fun y => mul_le_mul_of_nonneg_right (farCoulombKernel_le hR _) (norm_nonneg _))
    _ = _ := by rw [integral_const_mul, L1.norm_eq_integral_norm (hρ.toLp ρ)]
                congr 1
                exact integral_congr_ae ((hρ.coeFn_toLp.fun_comp norm).symm)

/-- The defining integral is absolutely convergent at every spatial point. -/
theorem integrable_coulombPotential {ρ : Spatial.EuclideanSpace3 → ℂ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) (x : Spatial.EuclideanSpace3) :
    Integrable (fun y => (‖x - y‖⁻¹ : ℂ) * ρ y) volume := by
  have hs : Measurable (fun y : Spatial.EuclideanSpace3 => x - y) :=
    measurable_const.sub measurable_id
  have hn : Measurable (fun y : Spatial.EuclideanSpace3 => ‖x - y‖) := hs.norm
  have hc : Measurable (fun y : Spatial.EuclideanSpace3 => (‖x - y‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hn
  have hk : AEStronglyMeasurable
      (fun y : Spatial.EuclideanSpace3 => (‖x - y‖ : ℂ)⁻¹) volume :=
    hc.inv.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun y => (‖x - y‖⁻¹ : ℂ) * ρ y) volume :=
    hk.mul h₁.aestronglyMeasurable
  apply (integrable_norm_iff hm).mp
  have hi := (integrable_nearCoulomb_norm 1 (by norm_num) h₃ x).add
    (integrable_farCoulomb_norm 1 (by norm_num) h₁ x)
  convert hi using 1
  funext y
  simp only [Pi.add_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  rw [← add_mul, local_add_farCoulombKernel]

/-- The exact source near/far estimate for every radius and the same density representative. -/
theorem norm_coulombPotential_le {ρ : Spatial.EuclideanSpace3 → ℂ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume)
    (R : ℝ) (hR : 0 < R) (x : Spatial.EuclideanSpace3) :
    ‖coulombPotential ρ x‖ ≤
      ((8 * Real.pi / 3) ^ (2 / 3 : ℝ) * R) * ‖h₃.toLp ρ‖ +
        R⁻¹ * ‖h₁.toLp ρ‖ := by
  have he : (fun y => ‖(‖x - y‖⁻¹ : ℂ) * ρ y‖) =
      (fun y => localCoulombKernel R (x - y) * ‖ρ y‖ +
        farCoulombKernel R (x - y) * ‖ρ y‖) := by
    funext y
    rw [← add_mul, local_add_farCoulombKernel, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  calc
    _ ≤ ∫ y, ‖(‖x - y‖⁻¹ : ℂ) * ρ y‖ := norm_integral_le_integral_norm _
    _ ≤ _ := by
      rw [he, integral_add (integrable_nearCoulomb_norm R hR h₃ x)
        (integrable_farCoulomb_norm R hR h₁ x)]
      exact add_le_add (integral_nearCoulomb_norm_le R hR h₃ x)
        (integral_farCoulomb_norm_le R hR h₁ x)

end Spatial.Analysis
