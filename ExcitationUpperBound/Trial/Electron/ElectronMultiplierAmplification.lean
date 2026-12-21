import ExcitationUpperBound.Trial.Electron.ElectronOperatorAmplificationLaws
import ExcitationUpperBound.Analysis.Sobolev.SobolevCutoffOperator

/-! Scalar electron multipliers retain their literal pointwise action after
amplification, including on number-graph-valued electron functions. -/

noncomputable section
set_option autoImplicit false

namespace Spatial.Analysis

open MeasureTheory Filter

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem residualElectronBasisLift_multiplier
    (a : Spatial.EuclideanSpace3 → ℂ) (ha : Measurable a) {C : ℝ}
    (hC : ∀ᵐ x ∂volume, ‖a x‖ ≤ C) (v : H) (f : OnePhonon) :
    residualElectronBasisLift v (boundedMultiplier a ha hC f) =
      boundedMultiplier a ha hC (residualElectronBasisLift v f) := by
  apply Lp.ext
  filter_upwards [residualElectronBasisLift_ae v (boundedMultiplier a ha hC f),
    boundedMultiplier_ae a ha hC f,
    boundedMultiplier_ae a ha hC (residualElectronBasisLift v f),
    residualElectronBasisLift_ae v f] with x hl hs hv ht
  rw [hl, ← hs, ← hv, ht]
  exact mul_smul _ _ _

/-- Amplification of the original scalar multiplier is the same multiplier
on the original Hilbert-valued L² carrier. -/
theorem electronOperatorAmplification_multiplier (b : HilbertBasis I ℂ H)
    (a : Spatial.EuclideanSpace3 → ℂ) (ha : Measurable a) {C : ℝ}
    (hC : ∀ᵐ x ∂volume, ‖a x‖ ≤ C) :
    electronOperatorAmplification b (boundedMultiplier a ha hC) =
      boundedMultiplier (E := H) a ha hC := by
  apply electronBoundedMap_ext b
  intro i f
  rw [electronOperatorAmplification_basisLift]
  exact residualElectronBasisLift_multiplier a ha hC (b i) f

theorem electronOperatorAmplification_cutoff_ae (b : HilbertBasis I ℂ H)
    (R : ℝ) (hR : 0 < R) (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    electronOperatorAmplification b
      (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR) F =ᵐ[volume]
        fun x => (spatialCutoff R x : ℂ) • F x := by
  rw [spatialCutoffDerivativeMultiplier, electronOperatorAmplification_multiplier]
  exact (boundedMultiplier_ae _ _ _ F).symm

/-- The Sobolev cutoff on the scalar electron factor gives its actual
pointwise cutoff on the amplified electron value. -/
theorem electronSobolevAmplification_cutoff_ae (b : HilbertBasis I ℂ H)
    (R : ℝ) (hR : 0 < R) (T : OnePhonon →L[ℂ] SobolevWeakSpace 1)
    (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    (electronSobolevAmplification b ((sobolevCutoffOperator 1 R hR).comp T) F).val
      (SobolevMultiIndex.zero 1) =ᵐ[volume] fun x =>
        (spatialCutoff R x : ℂ) •
          (electronSobolevAmplification b T F).val (SobolevMultiIndex.zero 1) x := by
  have he : (sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).comp
      ((sobolevCutoffOperator 1 R hR).comp T) =
        (spatialCutoffDerivativeMultiplier (SobolevMultiIndex.zero 1) R hR).comp
          ((sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1)).comp T) := by
    apply ContinuousLinearMap.ext
    intro f
    convert! sobolevCutoffOperator_zeroth 1 R hR (T f) using 1
  rw [electronSobolevAmplification_component, he, electronOperatorAmplification_comp,
    electronSobolevAmplification_component b T F]
  simp only [ContinuousLinearMap.comp_apply]
  exact electronOperatorAmplification_cutoff_ae b R hR _

theorem electronSobolevAmplification_cutoff_support (b : HilbertBasis I ℂ H)
    (R : ℝ) (hR : 0 < R) (T : OnePhonon →L[ℂ] SobolevWeakSpace 1)
    (F : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ∀ᵐ x ∂volume, 2 * R < ‖x‖ →
      (electronSobolevAmplification b ((sobolevCutoffOperator 1 R hR).comp T) F).val
        (SobolevMultiIndex.zero 1) x = 0 := by
  filter_upwards [electronSobolevAmplification_cutoff_ae b R hR T F] with x hx hnorm
  rw [hx, spatialCutoff_eq_zero hR hnorm.le, Complex.ofReal_zero, zero_smul]

end Spatial.Analysis
