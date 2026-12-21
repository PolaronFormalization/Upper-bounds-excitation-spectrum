import ExcitationUpperBound.Pekar.Field.FieldOrdinaryDerivativeClass
import ExcitationUpperBound.Analysis.Sobolev.SmoothL2WeakCoordinateDerivative
import ExcitationUpperBound.Pekar.Field.FieldWeakDerivatives
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis

theorem pekarFieldOrdinaryDerivative_weak (j : Fin 3) (φ : CompactSchwartzTest) :
    ⟪CompactSchwartzTest.toLp 2 φ,hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j])⟫_ℂ =
      -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ),pekarChosenField⟫_ℂ := by
  let u : Spatial.EuclideanSpace3 → ℂ := fun y => (pekarFieldConvolutionRepresentative y:ℂ)
  have hu : ContDiff ℝ ∞ u := by
    convert Complex.ofRealCLM.contDiff.comp pekarFieldConvolutionRepresentative_contDiff using 1 <;> rfl
  have h := smoothL2_weak_coordinate_derivative u hu
    memLp_pekarFieldConvolutionRepresentative_complex j (memLp_pekarField_complex_coordinate_derivative j) φ
  have huc : memLp_pekarFieldConvolutionRepresentative_complex.toLp u=pekarChosenField := by
    apply Lp.ext
    exact memLp_pekarFieldConvolutionRepresentative_complex.coeFn_toLp.trans pekarChosenField_ae_convolution.symm
  have hdc : (memLp_pekarField_complex_coordinate_derivative j).toLp
      (fun x => fderiv ℝ u x (momentumAxis j)) =
      hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j]) := by
    apply Lp.ext
    filter_upwards [(memLp_pekarField_complex_coordinate_derivative j).coeFn_toLp,
      hessianRealFieldInclusion_ae (pekarFieldOrdinaryWordL2 [j]),
      pekarFieldOrdinaryWordL2_ae [j]] with x hd hi hr
    rw [hd,hi,hr]
    exact congrFun (pekarField_complex_coordinate_derivative j) x
  rw [huc,hdc] at h
  exact h

theorem pekarFieldOrdinaryDerivative_inclusion (j : Fin 3) :
    hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j]) = -pekarChosenFieldSpatialGenerator j := by
  let v := hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j])-(-pekarChosenFieldSpatialGenerator j)
  have htest (φ : CompactSchwartzTest) : ⟪CompactSchwartzTest.toLp 2 φ,v⟫_ℂ=0 := by
    dsimp only [v]
    rw [inner_sub_right,pekarFieldOrdinaryDerivative_weak,pekarChosenField_weakDerivative,sub_self]
  have he := (CompactSchwartzTest.denseRange_toLp 2 (by norm_num)).equalizer
    (continuous_id.inner (continuous_const : Continuous (fun _ : Spatial.OnePhonon => v)))
    (continuous_const : Continuous (fun _ : Spatial.OnePhonon => (0:ℂ))) (funext htest)
  have hz : v=0 := (inner_self_eq_zero (𝕜 := ℂ)).mp (congrFun he v)
  exact sub_eq_zero.mp hz

theorem pekarFieldOrdinaryDerivative_eq_negative_generator (j : Fin 3) :
    pekarFieldOrdinaryWordL2 [j] = -pekarChosenFieldRealSpatialGenerator j := by
  apply hessianRealFieldIsometry.injective
  change hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j]) = hessianRealFieldInclusion (-pekarChosenFieldRealSpatialGenerator j)
  rw [map_neg,pekarChosenFieldRealSpatialGenerator_inclusion,pekarFieldOrdinaryDerivative_inclusion]

end Spatial.Analysis
