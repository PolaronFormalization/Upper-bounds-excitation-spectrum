import ExcitationUpperBound.Trial.Electron.ElectronTranslationDerivatives
import ExcitationUpperBound.Analysis.L2ProductIntegrability

/-!
# L¹ derivatives of compactly supported electron H¹ vectors

Restriction to one fixed larger ball gives a bounded L²-to-L¹ map. For
small translations that map agrees with the actual translated function,
so the existing strong L² derivative yields the strong L¹ derivative.
-/

noncomputable section

namespace Spatial.Analysis

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positive translation on Hilbert-valued Bochner L¹. -/
def bochnerTranslationL1 (y : Spatial.EuclideanSpace3) :
    Lp H 1 (volume : Measure Spatial.EuclideanSpace3) →ₗᵢ[ℂ]
      Lp H 1 (volume : Measure Spatial.EuclideanSpace3) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + y) (measurePreserving_add_right volume y)

omit [CompleteSpace H] in
theorem bochnerTranslationL1_ae (y : Spatial.EuclideanSpace3)
    (F : Lp H 1 (volume : Measure Spatial.EuclideanSpace3)) :
    bochnerTranslationL1 y F =ᵐ[volume] fun x => F (x + y) :=
  Lp.coeFn_compMeasurePreserving F (measurePreserving_add_right volume y)

/-- A fixed ball restriction as a continuous L²-to-L¹ map. -/
def ballL2ToL1 (R : ℝ) :
    Lp H 2 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ]
      Lp H 1 (volume : Measure Spatial.EuclideanSpace3) :=
  finiteSetL2ToL1 volume (closedBall (0 : Spatial.EuclideanSpace3) R)
    measurableSet_closedBall (isCompact_closedBall 0 R).measure_ne_top

theorem ballL2ToL1_ae (R : ℝ) (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ballL2ToL1 R F =ᵐ[volume] (closedBall (0 : Spatial.EuclideanSpace3) R).indicator F :=
  finiteSetL2ToL1_ae _ _ _ _ _

theorem ballL2ToL1_ae_of_support {R S : ℝ} (hRS : R ≤ S)
    (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3))
    (hF : ∀ᵐ x ∂volume, R < ‖x‖ → F x = 0) :
    ballL2ToL1 S F =ᵐ[volume] F := by
  filter_upwards [ballL2ToL1_ae S F, hF] with x hx hs
  rw [hx]
  by_cases hxs : x ∈ closedBall (0 : Spatial.EuclideanSpace3) S
  · exact indicator_of_mem hxs _
  · rw [indicator_of_notMem hxs]
    have hnorm : S < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hxs
    exact (hs (lt_of_le_of_lt hRS hnorm)).symm

/-- A small translation stays inside the single larger ball. -/
theorem ballL2ToL1_translation {R : ℝ}
    (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3))
    (hF : ∀ᵐ x ∂volume, R < ‖x‖ → F x = 0)
    (y : Spatial.EuclideanSpace3) (hy : ‖y‖ < 1) :
    bochnerTranslationL1 y (ballL2ToL1 (R + 1) F) =
      ballL2ToL1 (R + 1) (electronTranslationL2 y F) := by
  apply Lp.ext
  have hp := (measurePreserving_add_right (volume : Measure Spatial.EuclideanSpace3) y).quasiMeasurePreserving
  have hbase := ballL2ToL1_ae_of_support (by linarith : R ≤ R + 1) F hF
  filter_upwards [bochnerTranslationL1_ae y (ballL2ToL1 (R + 1) F),
    hp.ae hbase, hp.ae hF, ballL2ToL1_ae (R + 1) (electronTranslationL2 y F),
    electronTranslationL2_ae y F] with x ht hb hs hm he
  rw [ht, hb, hm]
  by_cases hx : x ∈ closedBall (0 : Spatial.EuclideanSpace3) (R + 1)
  · rw [indicator_of_mem hx, he]
  · rw [indicator_of_notMem hx]
    apply hs
    have hx' : R + 1 < ‖x‖ := by
      simpa only [mem_closedBall, dist_zero_right, not_le] using hx
    have hn : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (x + y) y
    linarith

/-- The actual compactly supported vector weak H¹ graph has a strong
Bochner L¹ translation derivative. The cutoff map is only an auxiliary
continuous map and preserves the representatives of all four components. -/
theorem compactResidualElectron_translation_hasDerivAt
    (b : HilbertBasis I ℂ H) (G : ResidualElectronSobolevSpace H) (R : ℝ)
    (hG : ∀ᵐ x ∂volume, R < ‖x‖ → G.val (SobolevMultiIndex.zero 1) x = 0)
    (j : Fin 3) :
    HasDerivAt
      (fun t : ℝ => bochnerTranslationL1 (t • momentumAxis j)
        (ballL2ToL1 (R + 1) (G.val (SobolevMultiIndex.zero 1))))
      (ballL2ToL1 (R + 1) (G.val (sobolevFirstIndex j))) 0 := by
  have h := ((ballL2ToL1 (H := H) (R + 1)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (residualElectronSobolev_translation_hasDerivAt b G j)
  have he : (fun t : ℝ => bochnerTranslationL1 (t • momentumAxis j)
        (ballL2ToL1 (R + 1) (G.val (SobolevMultiIndex.zero 1)))) =ᶠ[𝓝 0]
      (fun t : ℝ => ballL2ToL1 (R + 1)
        (electronTranslationL2 (t • momentumAxis j) (G.val (SobolevMultiIndex.zero 1)))) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    apply ballL2ToL1_translation _ hG
    simpa only [mem_ball, dist_zero_right, norm_smul, momentumAxis_norm, mul_one] using ht
  exact h.congr_of_eventuallyEq he

end Spatial.Analysis
