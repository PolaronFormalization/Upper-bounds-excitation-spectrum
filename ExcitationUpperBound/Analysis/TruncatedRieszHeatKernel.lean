import ExcitationUpperBound.Analysis.Riesz.RieszHeatMixture
import ExcitationUpperBound.Analysis.Translation.SpatialHeatKernelFourier
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Actual compact-time heat cutoffs for the order-one Riesz kernel. Joint
integrability precedes every ordinary Fubini interchange. No singular cutoff
limit or L²-valued time-continuity assumption is made. -/
noncomputable section
open MeasureTheory Set Filter
namespace Spatial.Analysis

/-- The real weighted heat integrand before the constant `1/√π`. -/
def truncatedRieszHeatIntegrand (t : ℝ) (x : Spatial.EuclideanSpace3) : ℝ :=
  t ^ (-(1 : ℝ) / 2) * spatialHeatKernel t x

/-- The exact finite positive-time cutoff kernel on the original spatial volume. -/
def truncatedRieszHeatKernel (ε R : ℝ) (x : Spatial.EuclideanSpace3) : ℝ :=
  (1 / Real.sqrt Real.pi) * ∫ t in Icc ε R, truncatedRieszHeatIntegrand t x

lemma measurable_truncatedRieszHeatIntegrand :
    Measurable (fun q : ℝ × Spatial.EuclideanSpace3 => truncatedRieszHeatIntegrand q.1 q.2) := by
  have hm := (measurable_fst.pow_const (-(1 : ℝ) / 2)).mul measurable_spatialHeatKernel_joint
  simpa only [truncatedRieszHeatIntegrand, Pi.mul_def] using hm

lemma integrableOn_truncatedRieszHeatWeight {ε R : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ) / 2)) (Icc ε R) volume := by
  apply ContinuousOn.integrableOn_Icc
  exact continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt (hε.trans_le ht.1)))

lemma integral_norm_truncatedRieszHeatIntegrand {t : ℝ} (ht : 0 < t) :
    (∫ x, ‖truncatedRieszHeatIntegrand t x‖) = t ^ (-(1 : ℝ) / 2) := by
  have hn : (fun x => ‖truncatedRieszHeatIntegrand t x‖) =
      (fun x => truncatedRieszHeatIntegrand t x) := by
    funext x
    exact Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg ht.le _) (spatialHeatKernel_nonneg ht x))
  rw [hn]
  change (∫ x, t ^ (-(1 : ℝ) / 2) * spatialHeatKernel t x) = _
  rw [integral_const_mul, spatialHeatKernel_integral ht, mul_one]

/-- Genuine absolute joint integrability on the finite positive-time interval. -/
theorem integrable_truncatedRieszHeatIntegrand {ε R : ℝ} (hε : 0 < ε) :
    Integrable (fun q : ℝ × Spatial.EuclideanSpace3 => truncatedRieszHeatIntegrand q.1 q.2)
      ((volume.restrict (Icc ε R)).prod volume) := by
  apply (integrable_prod_iff measurable_truncatedRieszHeatIntegrand.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (spatialHeatKernel_integrable (hε.trans_le ht.1)).const_mul _
  · apply (integrableOn_truncatedRieszHeatWeight (R := R) hε).congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (integral_norm_truncatedRieszHeatIntegrand (hε.trans_le ht.1)).symm

/-- The actual cutoff kernel is spatially integrable. -/
theorem integrable_truncatedRieszHeatKernel {ε R : ℝ} (hε : 0 < ε) :
    Integrable (truncatedRieszHeatKernel ε R) volume :=
  (integrable_truncatedRieszHeatIntegrand (R := R) hε).integral_prod_right.const_mul _

private lemma integral_phase_truncatedRieszHeatIntegrand {t : ℝ} (ht : 0 < t)
    (p : Spatial.EuclideanSpace3) :
    (∫ x, physicalPhase p x * (truncatedRieszHeatIntegrand t x : ℂ)) =
      ((t ^ (-(1 : ℝ) / 2) * Real.exp (-t * ‖p‖ ^ 2) : ℝ) : ℂ) := by
  have he : (fun x => physicalPhase p x * (truncatedRieszHeatIntegrand t x : ℂ)) =
      (fun x => ((t ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        (physicalPhase p x * (spatialHeatKernel t x : ℂ))) := by
    funext x
    rw [truncatedRieszHeatIntegrand, Complex.ofReal_mul]
    ring
  rw [he, integral_const_mul, integral_physicalPhase_spatialHeatKernel ht, Complex.ofReal_mul]

/-- The finite-cutoff Fourier multiplier has exactly the existing physical
amplitude. This assertion concerns an ordinary integrable representative. -/
theorem physicalFourierIntegral_truncatedRieszHeatKernel {ε R : ℝ}
    (hε : 0 < ε) (_hεR : ε ≤ R) (p : Spatial.EuclideanSpace3) :
    physicalFourierIntegral (fun x => (truncatedRieszHeatKernel ε R x : ℂ)) p =
      (dilationAmplitude (2 * Real.pi) : ℂ) * (1 / Real.sqrt Real.pi : ℂ) *
        ((∫ t in Icc ε R, t ^ (-(1 : ℝ) / 2) * Real.exp (-t * ‖p‖ ^ 2) : ℝ) : ℂ) := by
  have hreal := integrable_truncatedRieszHeatIntegrand (R := R) hε
  have hphase : AEStronglyMeasurable
      (fun q : ℝ × Spatial.EuclideanSpace3 => physicalPhase p q.2)
      ((volume.restrict (Icc ε R)).prod volume) :=
    ((continuous_physicalPhase p).measurable.comp measurable_snd).aestronglyMeasurable
  have hj : Integrable (fun q : ℝ × Spatial.EuclideanSpace3 =>
      physicalPhase p q.2 * (truncatedRieszHeatIntegrand q.1 q.2 : ℂ))
      ((volume.restrict (Icc ε R)).prod volume) := by
    apply hreal.ofReal.bdd_mul (c := 1) hphase
    exact Eventually.of_forall (fun q => (physicalPhase_norm p q.2).le)
  have he (x : Spatial.EuclideanSpace3) :
      physicalPhase p x * (truncatedRieszHeatKernel ε R x : ℂ) =
        (1 / Real.sqrt Real.pi : ℂ) *
          ∫ t in Icc ε R, physicalPhase p x * (truncatedRieszHeatIntegrand t x : ℂ) := by
    rw [truncatedRieszHeatKernel, Complex.ofReal_mul, ← integral_complex_ofReal, integral_const_mul]
    push_cast
    ring
  unfold physicalFourierIntegral
  change (dilationAmplitude (2 * Real.pi) : ℂ) *
    (∫ x, physicalPhase p x * (truncatedRieszHeatKernel ε R x : ℂ)) = _
  simp_rw [he]
  rw [integral_const_mul, ← integral_integral_swap hj]
  have ht : (∫ t in Icc ε R, ∫ x,
      physicalPhase p x * (truncatedRieszHeatIntegrand t x : ℂ)) =
      ∫ t in Icc ε R,
        ((t ^ (-(1 : ℝ) / 2) * Real.exp (-t * ‖p‖ ^ 2) : ℝ) : ℂ) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact integral_phase_truncatedRieszHeatIntegrand (hε.trans_le ht.1) p
  rw [ht, integral_complex_ofReal]
  ring

end Spatial.Analysis
