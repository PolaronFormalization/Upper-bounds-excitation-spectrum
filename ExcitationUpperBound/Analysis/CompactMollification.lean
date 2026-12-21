import ExcitationUpperBound.Analysis.MollifierApproximation
import ExcitationUpperBound.Analysis.ConvolutionRepresentation
import ExcitationUpperBound.Analysis.SmoothConvolution

noncomputable section
open MeasureTheory Set
open scoped Topology ContDiff Pointwise ENNReal
namespace Spatial.Analysis

lemma compactMollification_support (ε : ℝ) (hε : 0 < ε)
    (v : Spatial.EuclideanSpace3 → ℂ) (hvc : HasCompactSupport v) :
    tsupport (smoothConvolution (spatialMollifier ε) v) ⊆
      tsupport (spatialMollifier ε) + tsupport v := by
  apply smoothConvolution_support (spatialMollifier_hasCompactSupport hε) v
    (tsupport v) hvc.isCompact
  exact Filter.Eventually.of_forall (fun y hy => image_eq_zero_of_notMem_tsupport hy)

/-- The ordinary radius bound follows from the exact Minkowski support inclusion. -/
lemma compactMollification_support_closedBall (ε : ℝ) (hε : 0 < ε)
    (v : Spatial.EuclideanSpace3 → ℂ) (hvc : HasCompactSupport v) (R : ℝ)
    (hvR : tsupport v ⊆ Metric.closedBall 0 R) :
    tsupport (smoothConvolution (spatialMollifier ε) v) ⊆ Metric.closedBall 0 (ε + R) := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp (compactMollification_support ε hε v hvc hx)
  have ha' : ‖a‖ ≤ ε := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using spatialMollifier_support hε ha
  have hb' : ‖b‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hvR hb
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_add_le a b).trans (add_le_add ha' hb')

lemma compactMollification_hasCompactSupport (ε : ℝ) (hε : 0 < ε)
    (v : Spatial.EuclideanSpace3 → ℂ) (hvc : HasCompactSupport v) :
    HasCompactSupport (smoothConvolution (spatialMollifier ε) v) :=
  ((spatialMollifier_hasCompactSupport hε).isCompact.add hvc.isCompact).of_isClosed_subset
    (isClosed_tsupport _) (compactMollification_support ε hε v hvc)

/-- Smooth the compact integrable representative using the actual fixed radial mollifier. -/
def compactMollification (ε : ℝ) (hε : 0 < ε) (v : Spatial.EuclideanSpace3 → ℂ)
    (hv : Integrable v volume) (hvc : HasCompactSupport v) : CompactSchwartzTest :=
  CompactSchwartzTest.ofFunction (smoothConvolution (spatialMollifier ε) v)
    (smoothConvolution_contDiff (spatialMollifier_contDiff ε)
      (spatialMollifier_hasCompactSupport hε) hv)
    (compactMollification_hasCompactSupport ε hε v hvc)

@[simp] lemma compactMollification_apply (ε : ℝ) (hε : 0 < ε)
    (v : Spatial.EuclideanSpace3 → ℂ) (hv : Integrable v volume)
    (hvc : HasCompactSupport v) (x : Spatial.EuclideanSpace3) :
    (compactMollification ε hε v hv hvc).val x =
      smoothConvolution (spatialMollifier ε) v x := rfl

/-- The existing vector-valued smoothing theorem supplies all derivatives. -/
lemma compactMollification_iteratedFDeriv (ε : ℝ) (hε : 0 < ε)
    (v : Spatial.EuclideanSpace3 → ℂ) (hv : Integrable v volume)
    (hvc : HasCompactSupport v) (n : ℕ) (x : Spatial.EuclideanSpace3)
    (h : Fin n → Spatial.EuclideanSpace3) :
    iteratedFDeriv ℝ n (compactMollification ε hε v hv hvc).val x h =
      ∫ y, iteratedFDeriv ℝ n (spatialMollifier ε) (x - y) h • v y ∂volume :=
  smoothConvolution_iteratedFDeriv (spatialMollifier_contDiff ε)
    (spatialMollifier_hasCompactSupport hε) hv n x h

/-- The ordinary convolution of the canonical classes is exactly the existing smooth
convolution of the chosen representatives. This identity holds for the totalized integrals. -/
lemma ordinaryConvolution_mollifier_eq_smoothConvolution (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (ε : ℝ) (hε : 0 < ε) (v : Spatial.EuclideanSpace3 → ℂ)
    (hu : MemLp v p volume) :
    ordinaryConvolution p (mollifierLp ε hε) (hu.toLp v) =
      smoothConvolution (spatialMollifier ε) v := by
  rw [ordinaryConvolution_eq_of_ae_eq p (mollifierLp ε hε) (hu.toLp v)
    (mollifierLp_ae ε hε) hu.coeFn_toLp]
  funext x
  have hswap := convolution_mul_swap (𝕜 := ℂ)
    (μ := (volume : Measure Spatial.EuclideanSpace3))
    (f := fun a => (spatialMollifier ε a : ℂ)) (g := v) (x := x)
  change (∫ a, (spatialMollifier ε a : ℂ) * v (x - a) ∂volume) =
    ∫ y, (spatialMollifier ε (x - y) : ℂ) * v y ∂volume at hswap
  calc
    (∫ a, (spatialMollifier ε a : ℂ) * v (x - a) ∂volume) =
        ∫ y, (spatialMollifier ε (x - y) : ℂ) * v y ∂volume := hswap
    _ = smoothConvolution (spatialMollifier ε) v x := by
      unfold smoothConvolution
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        change (spatialMollifier ε (x - y) : ℂ) * v y = spatialMollifier ε (x - y) • v y
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
        rfl)

/-- The compact smooth representative has precisely the `Lp` class of the vector integral. -/
lemma compactMollification_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (ε : ℝ) (hε : 0 < ε) (v : Spatial.EuclideanSpace3 → ℂ)
    (hv : Integrable v volume) (hvc : HasCompactSupport v) (hu : MemLp v p volume) :
    CompactSchwartzTest.toLp p (compactMollification ε hε v hv hvc) =
      mollifiedLp p ε hε (hu.toLp v) := by
  apply Lp.ext
  have hrep : mollifiedLp p ε hε (hu.toLp v) =ᵐ[volume]
      smoothConvolution (spatialMollifier ε) v :=
    (translationConvolution_ae p hp (mollifierLp ε hε) (hu.toLp v)).trans
      (Filter.EventuallyEq.of_eq
        (ordinaryConvolution_mollifier_eq_smoothConvolution p ε hε v hu))
  exact (CompactSchwartzTest.toLp_ae p (compactMollification ε hε v hv hvc)).trans hrep.symm

end Spatial.Analysis
