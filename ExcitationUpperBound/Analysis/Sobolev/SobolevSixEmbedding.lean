import ExcitationUpperBound.Analysis.CompactSobolevEstimate
import ExcitationUpperBound.Analysis.Sobolev.SobolevCoreApproximation
import ExcitationUpperBound.Analysis.LpRepresentativeLimits
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! The sharp L⁶ estimate on the actual complex H¹ weak graph. The compact core and
Fatou's lemma extend the estimate to the existing zeroth-coordinate representative. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Spatial.Analysis

/-- The first derivative coordinate in the existing order-one graph. -/
def sobolevFirstIndex (j : Fin 3) : SobolevMultiIndex 1 :=
  (SobolevMultiIndex.zero 1).increment j (by simp [SobolevMultiIndex.degree,
    SobolevMultiIndex.zero])

lemma sobolevTestDerivative_firstIndex (j : Fin 3) (φ : CompactSchwartzTest) :
    sobolevTestDerivative (sobolevFirstIndex j) φ =
      CompactSchwartzTest.coordinateDerivative j φ := by
  unfold sobolevFirstIndex
  rw [sobolevTestDerivative_increment, sobolevTestDerivative_zero]

/-- The Euclidean norm of the three actual weak first derivatives. -/
def sobolevGradientNorm (g : SobolevWeakSpace 1) : ℝ :=
  Real.sqrt (∑ j : Fin 3, ‖g.val (sobolevFirstIndex j)‖ ^ 2)

lemma continuous_sobolevGradientNorm : Continuous sobolevGradientNorm := by
  unfold sobolevGradientNorm
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ (fun j _ =>
    ((sobolevCoordinateCLM 1 (sobolevFirstIndex j)).continuous.norm.pow 2)))

private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

lemma compactTestToSobolev_first_coordinate (φ : CompactSchwartzTest) (j : Fin 3) :
    (compactTestToSobolev 1 φ).val (sobolevFirstIndex j) =
      CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ) := by
  change CompactSchwartzTest.toLp 2 (sobolevTestDerivative (sobolevFirstIndex j) φ) = _
  rw [sobolevTestDerivative_firstIndex]

lemma compactTestToSobolev_gradientNorm (φ : CompactSchwartzTest) :
    sobolevGradientNorm (compactTestToSobolev 1 φ) =
      Real.sqrt (∑ j : Fin 3,
        ‖CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ)‖ ^ 2) := by
  exact congrArg Real.sqrt (Finset.sum_congr rfl (fun j _ =>
    congrArg (fun u : Spatial.OnePhonon => ‖u‖ ^ 2)
      (compactTestToSobolev_first_coordinate φ j)))

/-- Sharp Sobolev bound for the actual representative of the zeroth H¹ coordinate. -/
theorem sobolev_eLpNorm_six_le (g : SobolevWeakSpace 1) :
    eLpNorm (g.val (SobolevMultiIndex.zero 1)) 6 volume ≤
      ENNReal.ofReal ((4 / Real.sqrt 3) * sobolevGradientNorm g) := by
  obtain ⟨_, _, f, _, _, _, ht⟩ := exists_sobolevCore_approximation 1 g
  have ht0 : Tendsto (fun n => CompactSchwartzTest.toLp 2 (f n)) atTop
      (𝓝 (g.val (SobolevMultiIndex.zero 1))) := by
    have he := ((sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).continuous.tendsto g).comp ht
    change Tendsto (fun n => (compactTestToSobolev 1 (f n)).val
      (SobolevMultiIndex.zero 1)) atTop (𝓝 (g.val (SobolevMultiIndex.zero 1))) at he
    simpa only [compactTestToSobolev_zeroth] using he
  obtain ⟨σ, hσ, hae⟩ := exists_strictMono_tendsto_ae_representatives ht0
    (fun n => (CompactSchwartzTest.toLp_ae 2 (f n)).symm)
    (Filter.Eventually.of_forall (fun _ => rfl))
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := (6 : ℝ≥0∞))
    (fun n => (f (σ n)).val.continuous.aestronglyMeasurable)
    (g.val (SobolevMultiIndex.zero 1))
    (Lp.aestronglyMeasurable _) hae
  have hb (n : ℕ) : eLpNorm ((f (σ n)).val) 6 volume ≤
      ENNReal.ofReal ((4 / Real.sqrt 3) *
        sobolevGradientNorm (compactTestToSobolev 1 (f (σ n)))) := by
    have he : eLpNorm ((f (σ n)).val) 6 volume =
        ENNReal.ofReal ‖CompactSchwartzTest.toLp 6 (f (σ n))‖ := by
      rw [ofReal_norm, Lp.eNorm_def]
      exact eLpNorm_congr_ae (CompactSchwartzTest.toLp_ae 6 (f (σ n))).symm
    rw [he, compactTestToSobolev_gradientNorm]
    exact ENNReal.ofReal_le_ofReal (compactSobolev_six_estimate _)
  have hlim : Tendsto (fun n => ENNReal.ofReal ((4 / Real.sqrt 3) *
      sobolevGradientNorm (compactTestToSobolev 1 (f (σ n))))) atTop
      (𝓝 (ENNReal.ofReal ((4 / Real.sqrt 3) * sobolevGradientNorm g))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul
        ((continuous_sobolevGradientNorm.tendsto g).comp (ht.comp hσ.tendsto_atTop)))
  exact hfatou.trans ((liminf_le_liminf (Eventually.of_forall hb)).trans_eq hlim.liminf_eq)

/-- Membership in L⁶ is proved for the original L² representative, without a new carrier. -/
theorem sobolev_memLp_six (g : SobolevWeakSpace 1) :
    MemLp (g.val (SobolevMultiIndex.zero 1)) 6 volume :=
  (sobolev_eLpNorm_six_le g).trans_lt ENNReal.ofReal_lt_top

/-- The actual L⁶ class of the zeroth weak-graph coordinate. -/
def sobolevToLpSix (g : SobolevWeakSpace 1) :
    Lp ℂ 6 (volume : Measure Spatial.EuclideanSpace3) :=
  (sobolev_memLp_six g).toLp (g.val (SobolevMultiIndex.zero 1))

lemma sobolevToLpSix_ae (g : SobolevWeakSpace 1) :
    sobolevToLpSix g =ᵐ[volume] g.val (SobolevMultiIndex.zero 1) :=
  (sobolev_memLp_six g).coeFn_toLp

/-- The sharp constant is retained after extension from compact tests to H¹. -/
theorem sobolevToLpSix_norm_le (g : SobolevWeakSpace 1) :
    ‖sobolevToLpSix g‖ ≤ (4 / Real.sqrt 3) * sobolevGradientNorm g := by
  rw [sobolevToLpSix, Lp.norm_toLp]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (sobolev_eLpNorm_six_le g)
  simpa only [ENNReal.toReal_ofReal (show 0 ≤ (4 / Real.sqrt 3) * sobolevGradientNorm g by
    unfold sobolevGradientNorm
    positivity)] using h

end Spatial.Analysis
