import ExcitationUpperBound.Analysis.Riesz.RieszHeatKernels
import ExcitationUpperBound.Analysis.Translation.SpatialHeatSemigroup
import Mathlib.MeasureTheory.Measure.Prod

/-! Tonelli's actual positive-time heat mixture for the singular Riesz convolution.
No finiteness or ordinary convolution is assumed in this extended-integral identity. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Spatial.Analysis

/-- Joint measurability includes totalized zero and negative time values. -/
lemma measurable_spatialHeatKernel_joint :
    Measurable (fun p : ℝ × Spatial.EuclideanSpace3 => spatialHeatKernel p.1 p.2) := by
  unfold spatialHeatKernel
  exact ((measurable_const.mul measurable_fst).pow_const (-(3 : ℝ) / 2)).mul
    ((((measurable_snd.norm.pow_const (2 : ℕ)).neg).div
      (measurable_const.mul measurable_fst)).exp)

/-- The positive-time weighted heat integrand, on the actual scalar and spatial carriers. -/
def rieszWeightedHeat (t : ℝ) (z : Spatial.EuclideanSpace3) : ℝ≥0∞ :=
  ENNReal.ofReal (t ^ (-(1 : ℝ) / 2) * spatialHeatKernel t z)

lemma measurable_rieszWeightedHeat_joint :
    Measurable (fun p : ℝ × Spatial.EuclideanSpace3 => rieszWeightedHeat p.1 p.2) :=
  ENNReal.measurable_ofReal.comp
    ((measurable_fst.pow_const (-(1 : ℝ) / 2)).mul measurable_spatialHeatKernel_joint)

lemma measurable_rieszWeightedHeat_time (z : Spatial.EuclideanSpace3) :
    Measurable (fun t : ℝ => rieszWeightedHeat t z) := by
  have hm : Measurable (fun t : ℝ => (t, z)) := measurable_id.prodMk measurable_const
  change Measurable ((fun p : ℝ × Spatial.EuclideanSpace3 =>
    rieszWeightedHeat p.1 p.2) ∘ (fun t : ℝ => (t, z)))
  exact measurable_rieszWeightedHeat_joint.comp hm

private def heatPair (x : Spatial.EuclideanSpace3) (q : ℝ × ℝ)
    (y : Spatial.EuclideanSpace3) : ℝ≥0∞ :=
  rieszWeightedHeat q.1 (x - y) * rieszWeightedHeat q.2 y

private lemma measurable_heatPair (x : Spatial.EuclideanSpace3) :
    Measurable (fun p : (ℝ × ℝ) × Spatial.EuclideanSpace3 => heatPair x p.1 p.2) := by
  have hs : Measurable (fun p : (ℝ × ℝ) × Spatial.EuclideanSpace3 => p.1.1) :=
    measurable_fst.fst
  have ht : Measurable (fun p : (ℝ × ℝ) × Spatial.EuclideanSpace3 => p.1.2) :=
    measurable_fst.snd
  have hy : Measurable (fun p : (ℝ × ℝ) × Spatial.EuclideanSpace3 => x - p.2) :=
    measurable_const.sub measurable_snd
  have hz : Measurable (fun p : (ℝ × ℝ) × Spatial.EuclideanSpace3 => p.2) := measurable_snd
  have hm₁ : Measurable (fun p : (ℝ × ℝ) × Spatial.EuclideanSpace3 => (p.1.1, x - p.2)) :=
    hs.prodMk hy
  have hm₂ : Measurable (fun p : (ℝ × ℝ) × Spatial.EuclideanSpace3 => (p.1.2, p.2)) :=
    ht.prodMk hz
  have h₁ := measurable_rieszWeightedHeat_joint.comp hm₁
  have h₂ := measurable_rieszWeightedHeat_joint.comp hm₂
  change Measurable (fun p : (ℝ × ℝ) × Spatial.EuclideanSpace3 =>
    rieszWeightedHeat p.1.1 (x - p.2) * rieszWeightedHeat p.1.2 p.2)
  simpa only [Function.comp_def, Pi.mul_def] using h₁.mul h₂

/-- The positive-time semigroup identity with both exact scalar weights retained. -/
lemma lintegral_weighted_heat_product {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x : Spatial.EuclideanSpace3) :
    (∫⁻ y, rieszWeightedHeat s (x - y) * rieszWeightedHeat t y) =
      ENNReal.ofReal (s ^ (-(1 : ℝ) / 2)) *
        ENNReal.ofReal (t ^ (-(1 : ℝ) / 2)) *
          ENNReal.ofReal (spatialHeatKernel (s + t) x) := by
  have hf : (fun y => rieszWeightedHeat s (x - y) * rieszWeightedHeat t y) =
      (fun y => (ENNReal.ofReal (s ^ (-(1 : ℝ) / 2)) *
        ENNReal.ofReal (t ^ (-(1 : ℝ) / 2))) *
          ENNReal.ofReal (spatialHeatKernel s (x - y) * spatialHeatKernel t y)) := by
    funext y
    unfold rieszWeightedHeat
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
      ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
      ENNReal.ofReal_mul (spatialHeatKernel_nonneg hs _)]
    ring
  rw [hf, lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  congr 1
  rw [← ofReal_integral_eq_lintegral_ofReal (spatialHeatKernel_product_integrable hs ht x)
    (Eventually.of_forall (fun y => mul_nonneg (spatialHeatKernel_nonneg hs _)
      (spatialHeatKernel_nonneg ht _))), integral_spatialHeatKernel_product hs ht]

/-- The exact outer heat-mixture identity holds even at the singular origin as an
extended integral. Only the two spatial singleton sets are removed in applying
heat representations. -/
theorem lintegral_rieszKernelOne_product_eq_heat_mixture (x : Spatial.EuclideanSpace3) :
    (∫⁻ y, ENNReal.ofReal (rieszKernelOne (x - y)) * ENNReal.ofReal (rieszKernelOne y)) =
      ENNReal.ofReal (1 / Real.sqrt Real.pi) ^ (2 : ℕ) *
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (s ^ (-(1 : ℝ) / 2)) *
            ENNReal.ofReal (t ^ (-(1 : ℝ) / 2)) *
              ENNReal.ofReal (spatialHeatKernel (s + t) x) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / Real.sqrt Real.pi)
  have hP := measurable_heatPair x
  have hnull : ∀ᵐ y : Spatial.EuclideanSpace3 ∂volume, y ≠ 0 ∧ y ≠ x := by
    have h₀ : ∀ᵐ y : Spatial.EuclideanSpace3 ∂volume, y ≠ 0 := by
      rw [ae_iff]
      simp
    have hx : ∀ᵐ y : Spatial.EuclideanSpace3 ∂volume, y ≠ x := by
      rw [ae_iff]
      simp
    exact h₀.and hx
  have hrep : (∫⁻ y, ENNReal.ofReal (rieszKernelOne (x - y)) *
      ENNReal.ofReal (rieszKernelOne y)) = c ^ 2 * ∫⁻ y, ∫⁻ q, heatPair x q y ∂μ.prod μ := by
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by exact ENNReal.ofReal_ne_top))]
    apply lintegral_congr_ae
    filter_upwards [hnull] with y hy
    rw [ofReal_rieszKernelOne_eq_heat (sub_ne_zero.mpr (Ne.symm hy.2)),
      ofReal_rieszKernelOne_eq_heat hy.1]
    have h₁ : Measurable (fun s : ℝ => rieszWeightedHeat s (x - y)) :=
      measurable_rieszWeightedHeat_time (x - y)
    have h₂ : Measurable (fun t : ℝ => rieszWeightedHeat t y) :=
      measurable_rieszWeightedHeat_time y
    have hprod := lintegral_prod_mul (μ := μ) (ν := μ) h₁.aemeasurable h₂.aemeasurable
    change (c * ∫⁻ s, rieszWeightedHeat s (x - y) ∂μ) *
      (c * ∫⁻ t, rieszWeightedHeat t y ∂μ) = c ^ 2 * ∫⁻ q, heatPair x q y ∂μ.prod μ
    rw [show (∫⁻ q, heatPair x q y ∂μ.prod μ) =
      (∫⁻ s, rieszWeightedHeat s (x - y) ∂μ) * ∫⁻ t, rieszWeightedHeat t y ∂μ from hprod]
    ring
  rw [hrep]
  congr 1
  have hswap := lintegral_lintegral_swap
    (μ := (volume : Measure Spatial.EuclideanSpace3)) (ν := μ.prod μ)
    (f := fun y q => heatPair x q y) (hP.comp measurable_swap).aemeasurable
  rw [hswap, lintegral_prod _ hP.lintegral_prod_right'.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro s hs
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact lintegral_weighted_heat_product hs ht x

end Spatial.Analysis
