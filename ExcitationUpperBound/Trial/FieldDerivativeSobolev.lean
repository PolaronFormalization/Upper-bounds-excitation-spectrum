import ExcitationUpperBound.Pekar.Field.FieldOrdinaryDerivativeClass
import ExcitationUpperBound.Pekar.Field.FieldOrthogonalCovariance
import ExcitationUpperBound.Pekar.Orbit.OrbitL2TranslationDerivative
import ExcitationUpperBound.Analysis.Sobolev.SmoothL2WeakCoordinateDerivative
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneConstruction
import ExcitationUpperBound.Trial.SobolevDerivativePairings
import Mathlib.Tactic.Linarith

/-!
# Sobolev membership of the actual Pekar field derivatives

Every ordinary derivative word already has an L² class in the supplied
source. Smooth compact-test integration by parts assembles these classes in
the actual order-one Sobolev graph. This gives noncompact pairings by the
previous translation argument and is sufficient for the momentum dressing.
-/


noncomputable section

namespace Spatial

open MeasureTheory Analysis
open scoped InnerProductSpace ContDiff

/-- The compact-test weak equation for every ordinary derivative word. -/
theorem pekarFieldOrdinaryWord_weak_derivative
    (w : List (Fin 3)) (j : Fin 3) (φ : CompactSchwartzTest) :
    ⟪CompactSchwartzTest.toLp 2 φ,
      hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 (j :: w))⟫_ℂ =
      -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ),
        hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 w)⟫_ℂ := by
  let f := coordinateWordDerivative w pekarFieldConvolutionRepresentative
  let u : Spatial.EuclideanSpace3 → ℂ := fun x => (f x : ℂ)
  have hf : ContDiff ℝ ∞ f :=
    coordinateWordDerivative_contDiff_infty _ pekarFieldConvolutionRepresentative_contDiff w
  have hu : ContDiff ℝ ∞ u := by
    exact Complex.ofRealCLM.contDiff.comp hf
  have huL2 : MemLp u 2 volume :=
    (memLp_pekarFieldConvolutionRepresentative_word w).ofReal
  have hder : (fun x => fderiv ℝ u x (momentumAxis j)) =
      fun x => ((coordinateWordDerivative (j :: w) pekarFieldConvolutionRepresentative x : ℝ) : ℂ) := by
    convert coordinateWordDerivative_clm Complex.ofRealCLM f hf [j] using 1 <;> rfl
  have hdL2 : MemLp (fun x => fderiv ℝ u x (momentumAxis j)) 2 volume := by
    rw [hder]
    exact (memLp_pekarFieldConvolutionRepresentative_word (j :: w)).ofReal
  have h := smoothL2_weak_coordinate_derivative u hu huL2 j hdL2 φ
  have hzero : huL2.toLp u = hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 w) := by
    apply Lp.ext
    filter_upwards [huL2.coeFn_toLp, hessianRealFieldInclusion_ae (pekarFieldOrdinaryWordL2 w),
      pekarFieldOrdinaryWordL2_ae w] with x h0 hi hr
    rw [h0, hi, hr]
  have hfirst : hdL2.toLp (fun x => fderiv ℝ u x (momentumAxis j)) =
      hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 (j :: w)) := by
    apply Lp.ext
    filter_upwards [hdL2.coeFn_toLp,
      hessianRealFieldInclusion_ae (pekarFieldOrdinaryWordL2 (j :: w)),
      pekarFieldOrdinaryWordL2_ae (j :: w)] with x hd hi hr
    rw [hd, hi, hr]
    exact congrFun hder x
  rw [hzero, hfirst] at h
  exact h

/-- The actual H¹ graph of any ordinary derivative word of the Pekar field. -/
def pekarFieldWordSobolev (w : List (Fin 3)) : SobolevWeakSpace 1 :=
  sobolevOrderOneOfWeakDerivatives
    (hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 w))
    (fun j => hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 (j :: w)))
    (pekarFieldOrdinaryWord_weak_derivative w)

@[simp] theorem pekarFieldWordSobolev_zero (w : List (Fin 3)) :
    (pekarFieldWordSobolev w).val (SobolevMultiIndex.zero 1) =
      hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 w) :=
  sobolevOrderOneCoordinates_zero _ _

@[simp] theorem pekarFieldWordSobolev_first (w : List (Fin 3)) (j : Fin 3) :
    (pekarFieldWordSobolev w).val (sobolevFirstIndex j) =
      hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 (j :: w)) :=
  sobolevOrderOneCoordinates_first _ _ _

/-- The empty ordinary derivative word is the original centered field. -/
theorem pekarFieldOrdinaryWordL2_nil_inclusion :
    hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 []) = pekarChosenField := by
  apply Lp.ext
  filter_upwards [hessianRealFieldInclusion_ae (pekarFieldOrdinaryWordL2 []),
    pekarFieldOrdinaryWordL2_ae [], pekarChosenField_ae_convolution]
      with x hi hr hφ
  exact hi.trans ((congrArg Complex.ofReal hr).trans hφ.symm)

/-- The literal ordinary derivative is the negative generator of the
`x-a` translation orbit. Uniqueness of its two actual L² derivatives fixes
this sign without any Hessian spectral decomposition. -/
theorem pekarFieldDerivative_translationGenerator (j : Fin 3) :
    hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j]) =
      -pekarChosenFieldSpatialGenerator j := by
  have h := lpTranslation_sobolev_axis_hasDerivAt (pekarFieldWordSobolev []) j 0
  simp only [zero_add, lpTranslation_zero, pekarFieldWordSobolev_zero,
    pekarFieldWordSobolev_first, pekarFieldOrdinaryWordL2_nil_inclusion] at h
  exact neg_eq_iff_eq_neg.mp (h.unique (pekarChosenField_translation_axis_hasDerivAt_zero j))

/-- The three ordinary spatial derivatives have the scalar Gram matrix
proved from orthogonal covariance of the centered field. -/
theorem pekarFieldDerivative_gram (j k : Fin 3) :
    ⟪pekarFieldOrdinaryWordL2 [j], pekarFieldOrdinaryWordL2 [k]⟫_ℝ =
      if j = k then pekarFieldTranslationGramConstant else 0 := by
  have hreal (i : Fin 3) :
      pekarFieldOrdinaryWordL2 [i] = -pekarChosenFieldRealSpatialGenerator i := by
    apply hessianRealFieldIsometry.injective
    change hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [i]) =
      hessianRealFieldInclusion (-pekarChosenFieldRealSpatialGenerator i)
    rw [map_neg, pekarChosenFieldRealSpatialGenerator_inclusion,
      pekarFieldDerivative_translationGenerator]
  rw [hreal j, hreal k, inner_neg_left, inner_neg_right, neg_neg]
  exact pekarChosenFieldRealSpatialGenerator_gram j k

/-- Full L² integration by parts for arbitrary ordinary Pekar derivatives. -/
theorem pekarFieldOrdinaryWord_inner_derivative
    (w z : List (Fin 3)) (j : Fin 3) :
    ⟪pekarFieldOrdinaryWordL2 w, pekarFieldOrdinaryWordL2 (j :: z)⟫_ℝ =
      -⟪pekarFieldOrdinaryWordL2 (j :: w), pekarFieldOrdinaryWordL2 z⟫_ℝ := by
  have h := sobolev_derivative_inner (pekarFieldWordSobolev w) (pekarFieldWordSobolev z) j
  simp only [pekarFieldWordSobolev_zero, pekarFieldWordSobolev_first,
    hessianRealFieldInclusion_inner] at h
  have hr := congrArg Complex.re h
  simpa only [Complex.ofReal_re, Complex.neg_re] using hr

/-- A real Pekar derivative has zero pairing with its own coordinate
derivative. Decay and domain membership have already been established. -/
theorem pekarFieldOrdinaryWord_self_derivative_inner_eq_zero
    (w : List (Fin 3)) (j : Fin 3) :
    ⟪pekarFieldOrdinaryWordL2 w, pekarFieldOrdinaryWordL2 (j :: w)⟫_ℝ = 0 := by
  have h := pekarFieldOrdinaryWord_inner_derivative w w j
  have hc : ⟪pekarFieldOrdinaryWordL2 (j :: w), pekarFieldOrdinaryWordL2 w⟫_ℝ =
      ⟪pekarFieldOrdinaryWordL2 w, pekarFieldOrdinaryWordL2 (j :: w)⟫_ℝ :=
    real_inner_comm _ _
  rw [hc] at h
  linarith

end Spatial
