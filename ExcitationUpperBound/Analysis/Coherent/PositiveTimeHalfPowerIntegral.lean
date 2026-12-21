import ExcitationUpperBound.Analysis.HalfPowerConvolution
import Mathlib.MeasureTheory.Group.Prod

/-! The positive-time shear and exact half-power convolution coefficient.
All integrals are extended nonnegative integrals; no finiteness is assumed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Spatial.Analysis

private def halfPowerWeight (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (t ^ (-(1 : ℝ) / 2))
private lemma measurable_halfPowerWeight : Measurable halfPowerWeight :=
  ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-(1 : ℝ) / 2))

private def positiveTimeShearProfile (F : ℝ → ℝ≥0∞) (q : ℝ × ℝ) : ℝ≥0∞ :=
  if 0 < q.1 ∧ q.1 < q.2 then
    halfPowerWeight q.1 * halfPowerWeight (q.2 - q.1) * F q.2 else 0

private lemma measurable_positiveTimeShearProfile {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    Measurable (positiveTimeShearProfile F) := by
  have hzero : MeasurableSet {q : ℝ × ℝ | 0 < q.1} :=
    measurableSet_lt measurable_const measurable_fst
  have hlt : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hd : MeasurableSet {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2} := hzero.inter hlt
  have hp : Measurable (fun q : ℝ × ℝ =>
      halfPowerWeight q.1 * halfPowerWeight (q.2 - q.1) * F q.2) := by
    simpa only [Function.comp_def, Pi.mul_def, Pi.sub_def, id_eq] using
      ((measurable_halfPowerWeight.comp measurable_fst).mul
        (measurable_halfPowerWeight.comp (measurable_snd.sub measurable_fst))).mul
          (hF.comp measurable_snd)
  exact Measurable.ite hd hp measurable_const

private lemma lintegral_positiveTimeShearProfile {F : ℝ → ℝ≥0∞} (hF : Measurable F) (u : ℝ) :
    (∫⁻ s, positiveTimeShearProfile F (s, u)) =
      (Ioi (0 : ℝ)).indicator (fun u => ENNReal.ofReal Real.pi * F u) u := by
  have he : (fun s : ℝ => positiveTimeShearProfile F (s, u)) =
      (Ioo (0 : ℝ) u).indicator (fun s => halfPowerWeight s * halfPowerWeight (u - s) * F u) := by
    funext s
    by_cases hs : 0 < s ∧ s < u <;>
      simp [positiveTimeShearProfile, Set.indicator_apply, Set.mem_Ioo, hs]
  rw [he, lintegral_indicator measurableSet_Ioo]
  by_cases hu : 0 < u
  · rw [Set.indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu)]
    have hp : Measurable (fun s : ℝ => halfPowerWeight s * halfPowerWeight (u - s)) := by
      simpa only [Function.comp_def, Pi.mul_def, Pi.sub_def, id_eq] using measurable_halfPowerWeight.mul
        (measurable_halfPowerWeight.comp (measurable_const.sub measurable_id))
    rw [lintegral_mul_const (F u) hp]
    have hc : (∫⁻ s in Ioo (0 : ℝ) u, halfPowerWeight s * halfPowerWeight (u - s)) =
        ENNReal.ofReal Real.pi := by
      calc
        _ = ∫⁻ s in Ioo (0 : ℝ) u, ENNReal.ofReal (halfPowerConvolutionIntegrand u s) := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact (ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _)).symm
        _ = _ := lintegral_halfPowerConvolution u hu
    rw [hc]
  · rw [Ioo_eq_empty_of_le (le_of_not_gt hu), Measure.restrict_empty, lintegral_zero_measure,
      Set.indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu)]

/-- The exact time-simplex coefficient after the volume-preserving shear
(s,t) ↦ (s,s+t). This remains valid when either side is infinite. -/
theorem lintegral_positiveTime_halfPower_sum (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ (-(1 : ℝ) / 2)) * ENNReal.ofReal (t ^ (-(1 : ℝ) / 2)) * F (s + t)) =
        ENNReal.ofReal Real.pi * ∫⁻ u in Ioi (0 : ℝ), F u := by
  let B : ℝ × ℝ → ℝ≥0∞ := fun q => halfPowerWeight q.1 * halfPowerWeight q.2 * F (q.1 + q.2)
  let S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  have hB : Measurable B := by
    exact ((measurable_halfPowerWeight.comp measurable_fst).mul
      (measurable_halfPowerWeight.comp measurable_snd)).mul
        (hF.comp (measurable_fst.add measurable_snd))
  have hS : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioi
  have he : (fun q : ℝ × ℝ => positiveTimeShearProfile F (q.1, q.1 + q.2)) = S.indicator B := by
    funext q
    by_cases hs : 0 < q.1
    · by_cases ht : 0 < q.2
      · have hm : q ∈ S := ⟨hs, ht⟩
        have hd : 0 < q.1 ∧ q.1 < q.1 + q.2 := ⟨hs, by linarith⟩
        simp only [positiveTimeShearProfile, ite_eq_left hd, Set.indicator_of_mem hm, B,
          add_sub_cancel_left]
      · have hm : q ∉ S := fun h => ht h.2
        have hd : ¬(0 < q.1 ∧ q.1 < q.1 + q.2) := fun h => ht (by linarith [h.2])
        simp only [positiveTimeShearProfile, ite_eq_right hd, Set.indicator_of_notMem hm]
    · have hm : q ∉ S := fun h => hs h.1
      have hd : ¬(0 < q.1 ∧ q.1 < q.1 + q.2) := fun h => hs h.1
      simp only [positiveTimeShearProfile, ite_eq_right hd, Set.indicator_of_notMem hm]
  have hW := measurable_positiveTimeShearProfile hF
  have hMP : MeasurePreserving (fun q : ℝ × ℝ => (q.1, q.1 + q.2))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
    measurePreserving_prod_add _ _
  calc
    _ = ∫⁻ q in S, B q :=
      (setLIntegral_prod (μ := (volume : Measure ℝ)) (ν := volume)
        (s := Ioi (0 : ℝ)) (t := Ioi (0 : ℝ)) B hB.aemeasurable).symm
    _ = ∫⁻ q, S.indicator B q := (lintegral_indicator hS B).symm
    _ = ∫⁻ q : ℝ × ℝ, positiveTimeShearProfile F (q.1, q.1 + q.2) := by rw [he]
    _ = ∫⁻ q : ℝ × ℝ, positiveTimeShearProfile F q := hMP.lintegral_comp hW
    _ = ∫⁻ u : ℝ, ∫⁻ s : ℝ, positiveTimeShearProfile F (s, u) :=
      lintegral_prod_symm _ hW.aemeasurable
    _ = ∫⁻ u : ℝ, (Ioi (0 : ℝ)).indicator (fun u => ENNReal.ofReal Real.pi * F u) u :=
      lintegral_congr (fun u => lintegral_positiveTimeShearProfile hF u)
    _ = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal Real.pi * F u :=
      lintegral_indicator measurableSet_Ioi _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end Spatial.Analysis
