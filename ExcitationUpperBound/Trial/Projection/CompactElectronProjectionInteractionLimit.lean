import ExcitationUpperBound.Trial.Projection.CompactElectronProjectionInteraction

/-! Dominated convergence of the actual singular interaction kernel.
The domination is a constant on the fixed electron-support ball. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
namespace Spatial
open MeasureTheory Bosons Analysis Operators Filter
open scoped InnerProductSpace Topology

variable {I J : Type*} [Countable I]
local notation "WeightedSobolev" => ResidualElectronSobolevSpace PhononNumberFormGraph
local notation "zeroIndex" => SobolevMultiIndex.zero 1
local notation "cutoffForm" => weightedFullAlphaCutoffHermitianForm unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "singularForm" => weightedFullAlphaSingularHermitianForm unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

theorem electronFullCutoffInteractionKernel_tendsto (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (c : ℝ) (F G : WeightedSobolev) (y : Spatial.EuclideanSpace3) :
    Tendsto (fun n : ℕ => electronFullCutoffInteractionKernel b bN α hα P c F G
      (positiveNatCutoff n) y) atTop
      (𝓝 (electronFullSingularInteractionKernel b bN α hα P c F G y)) := by
  have ht := (weightedFullAlphaSingularHermitianForm_tendsto unitConfigurationWeight
    unitConfigurationWeight_measurable (r := 1) (by norm_num)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα c).comp
      positiveNatCutoff_tendsto
  have hu := ((ContinuousLinearMap.apply' _ (starRingEnd ℂ)
    (alphaFullFormGraphMap α (by linarith) (numberWeightedElectronSobolevFormInput F))).continuous.tendsto _).comp ht
  have hv := ((ContinuousLinearMap.apply ℂ ℂ
    (alphaFullFormGraphMap α (by linarith)
      (numberWeightedElectronSobolevFormInput (electronFiberNumberTranslate b bN P y G)))).continuous.tendsto _).comp hu
  simpa only [Function.comp_def,ContinuousLinearMap.apply_apply',ContinuousLinearMap.apply_apply,
    electronFullCutoffInteractionKernel,electronFullSingularInteractionKernel] using hv

theorem electronFullSingularInteractionKernel_zero (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (c : ℝ) (F G : WeightedSobolev) (R : ℝ)
    (hF : ∀ᵐ x ∂volume,R<‖x‖→F.val zeroIndex x=0)
    (hG : ∀ᵐ x ∂volume,R<‖x‖→G.val zeroIndex x=0)
    (y : Spatial.EuclideanSpace3) (hy : 2*R<‖y‖) :
    electronFullSingularInteractionKernel b bN α hα P c F G y=0 := by
  have ht := electronFullCutoffInteractionKernel_tendsto b bN α hα P c F G y
  have hz : Tendsto (fun n : ℕ => electronFullCutoffInteractionKernel b bN α hα P c F G
      (positiveNatCutoff n) y) atTop (𝓝 0) := by
    simpa only [electronFullCutoffInteractionKernel_zero b bN α hα P c F G _ R hF hG y hy]
      using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0))
  exact tendsto_nhds_unique ht hz

theorem integrable_of_uniform_bound_and_ball_support {f : Spatial.EuclideanSpace3→ℂ}
    (hm : AEStronglyMeasurable f volume) (C R : ℝ)
    (hb : ∀ y,‖f y‖≤C) (hz : ∀ y,R<‖y‖→f y=0) : Integrable f := by
  have hi : Integrable ((Metric.closedBall (0 : Spatial.EuclideanSpace3) R).indicator (fun _ => C)) :=
    (continuous_const.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Spatial.EuclideanSpace3) R)).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
  apply hi.mono' hm
  apply Eventually.of_forall
  intro y
  by_cases hy : y ∈ Metric.closedBall (0 : Spatial.EuclideanSpace3) R
  · rw [Set.indicator_of_mem hy]
    exact hb y
  · rw [Set.indicator_of_notMem hy,hz y (by simpa only [Metric.mem_closedBall,dist_zero_right,
      not_le] using hy),norm_zero]

theorem electronFullSingularInteractionKernel_integrable (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (c : ℝ) (F G : WeightedSobolev) (R : ℝ)
    (hF : ∀ᵐ x ∂volume,R<‖x‖→F.val zeroIndex x=0)
    (hG : ∀ᵐ x ∂volume,R<‖x‖→G.val zeroIndex x=0) :
    Integrable (electronFullSingularInteractionKernel b bN α hα P c F G) := by
  have hFi := compactNumberSobolevComponent_integrable F R zeroIndex hF
  have hGi := compactNumberSobolevComponent_integrable G R zeroIndex hG
  have hm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n : ℕ => (electronFullCutoffInteractionKernel_integrable b bN α hα P c F G
      (positiveNatCutoff n) hFi hGi).aestronglyMeasurable)
    (Eventually.of_forall (electronFullCutoffInteractionKernel_tendsto b bN α hα P c F G))
  apply integrable_of_uniform_bound_and_ball_support hm
    (‖singularForm α hα c‖*(‖alphaFullFormGraphMap α (by linarith)‖*‖F‖)*
      (‖alphaFullFormGraphMap α (by linarith)‖*‖G‖)) (2*R)
  · intro y
    exact electronFullFormKernel_bound b bN α hα P F G (singularForm α hα c) _ le_rfl y
  · exact electronFullSingularInteractionKernel_zero b bN α hα P c F G R hF hG

/-- The cutoff may be removed inside the physical relative-coordinate integral. -/
theorem electronFullCutoffInteractionKernel_integral_tendsto (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (bN : HilbertBasis I ℂ PhononNumberFormGraph) (α : ℝ) (hα : 1 ≤ α)
    (P : Spatial.EuclideanSpace3) (c : ℝ) (F G : WeightedSobolev) (R : ℝ)
    (hF : ∀ᵐ x ∂volume,R<‖x‖→F.val zeroIndex x=0)
    (hG : ∀ᵐ x ∂volume,R<‖x‖→G.val zeroIndex x=0) :
    Tendsto (fun n : ℕ => ∫ y,electronFullCutoffInteractionKernel b bN α hα P c F G
      (positiveNatCutoff n) y) atTop
      (𝓝 (∫ y,electronFullSingularInteractionKernel b bN α hα P c F G y)) := by
  let M := ‖singularForm α hα c‖+1
  let C := M*(‖alphaFullFormGraphMap α (by linarith)‖*‖F‖)*
    (‖alphaFullFormGraphMap α (by linarith)‖*‖G‖)
  let bound := (Metric.closedBall (0 : Spatial.EuclideanSpace3) (2*R)).indicator (fun _ => C)
  have hb : Integrable bound :=
    (continuous_const.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Spatial.EuclideanSpace3) (2*R))).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
  have ht₀ := (weightedFullAlphaSingularHermitianForm_tendsto unitConfigurationWeight
    unitConfigurationWeight_measurable (r := 1) (by norm_num)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα c).comp
      positiveNatCutoff_tendsto
  have hn : Continuous (fun B : BoundedForm (AlphaFullFormDomain α) => ‖B‖) := by
    have h := Continuous.dist (α := BoundedForm (AlphaFullFormDomain α))
      (β := BoundedForm (AlphaFullFormDomain α)) (f := id) (g := fun _ => 0)
      continuous_id continuous_const
    change Continuous (fun B : BoundedForm (AlphaFullFormDomain α) => dist B 0) at h
    have he : (fun B : BoundedForm (AlphaFullFormDomain α) => dist B 0)=
        (fun B => ‖B‖) := by
      funext B
      convert! (dist_eq_norm B (0 : BoundedForm (AlphaFullFormDomain α))) using 1
      congr 1
      exact (sub_zero B).symm
    rw [he] at h
    exact h
  have ht := (hn.tendsto _).comp ht₀
  have hM : ∀ᶠ n : ℕ in atTop,‖cutoffForm α hα c (positiveNatCutoff n)‖≤M :=
    ((tendsto_order.mp ht).2 M (by dsimp only [M]; linarith)).mono (fun _ h => h.le)
  apply tendsto_integral_filter_of_dominated_convergence bound
  · exact Eventually.of_forall (fun n => (electronFullCutoffInteractionKernel_integrable
      b bN α hα P c F G (positiveNatCutoff n)
      (compactNumberSobolevComponent_integrable F R zeroIndex hF)
      (compactNumberSobolevComponent_integrable G R zeroIndex hG)).aestronglyMeasurable)
  · filter_upwards [hM] with n hn
    apply Eventually.of_forall
    intro y
    by_cases hy : y ∈ Metric.closedBall (0 : Spatial.EuclideanSpace3) (2*R)
    · rw [show bound y=C from Set.indicator_of_mem hy _]
      exact electronFullFormKernel_bound b bN α hα P F G
        (cutoffForm α hα c (positiveNatCutoff n)) M hn y
    · rw [show bound y=0 from Set.indicator_of_notMem hy _,
        electronFullCutoffInteractionKernel_zero b bN α hα P c F G _ R hF hG y
          (by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hy),norm_zero]
  · exact hb
  · exact Eventually.of_forall (electronFullCutoffInteractionKernel_tendsto b bN α hα P c F G)

end Spatial
