import ExcitationUpperBound.Trial.Electron.ElectronSobolevGraphMaps
import ExcitationUpperBound.Trial.Electron.ElectronMultiplierAmplification
import ExcitationUpperBound.Analysis.Sobolev.CoordinateWordStructure
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneIndices

/-! Every weak first derivative of an actual cutoff electron section
has the same compact support. The proof uses the exact weak Leibniz rule
and support of the original smooth cutoff derivatives. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

theorem spatialCutoffCoefficientDerivative_zero_outside {m : ℕ}
    (β : SobolevMultiIndex m) (R : ℝ) (hR : 0<R)
    (x : Spatial.EuclideanSpace3) (hx : 2*R<‖x‖) :
    sobolevCoefficientDerivative β (fun y => (spatialCutoff R y : ℂ)) x=0 := by
  by_contra h
  have hmem : x∈tsupport (fun y => (spatialCutoff R y : ℂ)) :=
    coordinateWordDerivative_tsupport_subset _ β.word (subset_tsupport _ h)
  have hmem' : x∈tsupport (spatialCutoff R) :=
    tsupport_comp_subset (g := fun t : ℝ => (t : ℂ)) rfl (spatialCutoff R) hmem
  have hb := spatialCutoff_support hR hmem'
  simp only [Metric.mem_closedBall,dist_zero_right] at hb
  exact (not_le_of_gt hx) hb

variable {I H : Type*} [Countable I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem electronCutoffDerivativeMultiplier_support
    (b : HilbertBasis I ℂ H) {m : ℕ} (β : SobolevMultiIndex m)
    (R : ℝ) (hR : 0<R) (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ∀ᵐ x ∂volume,2*R<‖x‖ →
      electronOperatorAmplification b (spatialCutoffDerivativeMultiplier β R hR) F x=0 := by
  rw [spatialCutoffDerivativeMultiplier,electronOperatorAmplification_multiplier]
  filter_upwards [boundedMultiplier_ae (K := ℂ)
    (sobolevCoefficientDerivative β (fun y => (spatialCutoff R y : ℂ)))
    (contDiff_sobolevCoefficientDerivative β (contDiff_complex_spatialCutoff R)).continuous.measurable
    (spatialCutoffDerivativeConstant_bound β R hR) F] with x hx hout
  rw [← hx,spatialCutoffCoefficientDerivative_zero_outside β R hR x hout,zero_smul]

/-- All four actual H¹ components are supported in the original radius-2R ball. -/
theorem electronSobolevAmplification_cutoff_component_support
    (b : HilbertBasis I ℂ H) (R : ℝ) (hR : 0<R)
    (T : OnePhonon →L[ℂ] SobolevWeakSpace 1)
    (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) (β : SobolevMultiIndex 1) :
    ∀ᵐ x ∂volume,2*R<‖x‖ →
      (electronSobolevAmplification b ((sobolevCutoffOperator 1 R hR).comp T) F).val β x=0 := by
  obtain ⟨o,rfl⟩ := sobolevOrderOneIndexMap_surjective β
  cases o with
  | none => exact electronSobolevAmplification_cutoff_support b R hR T F
  | some j =>
    change ∀ᵐ x ∂volume,2*R<‖x‖ →
      (electronSobolevAmplification b ((sobolevCutoffOperator 1 R hR).comp T) F).val
        (sobolevFirstIndex j) x=0
    rw [← electronSobolevGraphMap_amplification,electronSobolevGraphMap_cutoff_first]
    filter_upwards [electronCutoffDerivativeMultiplier_support b (SobolevMultiIndex.zero 1)
        R hR ((electronSobolevAmplification b T F).val (sobolevFirstIndex j)),
      electronCutoffDerivativeMultiplier_support b (sobolevFirstIndex j)
        R hR ((electronSobolevAmplification b T F).val (SobolevMultiIndex.zero 1)),
      Lp.coeFn_add
        (electronOperatorAmplification b (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR)
          ((electronSobolevAmplification b T F).val (sobolevFirstIndex j)))
        (electronOperatorAmplification b (spatialCutoffDerivativeMultiplier (sobolevFirstIndex j) R hR)
          ((electronSobolevAmplification b T F).val (SobolevMultiIndex.zero 1)))]
      with x hzero hfirst hadd hout
    rw [hadd,Pi.add_apply,hzero hout,hfirst hout,add_zero]

end Spatial.Analysis
