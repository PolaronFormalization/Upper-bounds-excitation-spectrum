import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelWeakRegularity
import ExcitationUpperBound.Analysis.Sobolev.SobolevRealCoordinates
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneIndices
import ExcitationUpperBound.Analysis.CompactTestProfiles

/-! Actual real compact tests in the original real H¹ graph, for the
real-form definition of the normalized linearized nullspace. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

lemma compactTest_real_first_derivative (f : Spatial.EuclideanSpace3 → ℝ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (j : Fin 3)
    (x : Spatial.EuclideanSpace3) :
    ((CompactSchwartzTest.coordinateDerivative j
      (CompactSchwartzTest.ofRealFunction f hs hc)).val x).im = 0 := by
  rw [CompactSchwartzTest.coordinateDerivative_apply]
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x
    ((hs.differentiable (by simp) x).hasFDerivAt)
  have he : (fun y => (f y : ℂ)) = Complex.ofRealCLM ∘ f := rfl
  change (fderiv ℝ (fun y => (f y : ℂ)) x (momentumAxis j)).im = 0
  rw [he, hd.fderiv]
  change (((fderiv ℝ f x (momentumAxis j) : ℝ) : ℂ)).im = 0
  exact Complex.ofReal_im _

lemma compactTest_ofReal_mem_realGraph (f : Spatial.EuclideanSpace3 → ℝ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (compactTestToSobolev 1 (CompactSchwartzTest.ofRealFunction f hs hc)).val ∈
      sobolevRealWeakGraph 1 := by
  apply (mem_sobolevRealWeakGraph_iff _).mpr
  refine ⟨(compactTestToSobolev 1 _).property, ?_⟩
  intro β
  have hr : ∀ᵐ x ∂volume,
      ((compactTestToSobolev 1 (CompactSchwartzTest.ofRealFunction f hs hc)).val β x).im = 0 := by
    obtain ⟨o, rfl⟩ := sobolevOrderOneIndexMap_surjective β
    cases o with
    | none =>
      change ∀ᵐ x ∂volume, ((compactTestToSobolev 1 _).val (SobolevMultiIndex.zero 1) x).im = 0
      rw [compactTestToSobolev_zeroth]
      filter_upwards [CompactSchwartzTest.toLp_ae 2 (CompactSchwartzTest.ofRealFunction f hs hc)] with x hx
      rw [hx]
      rfl
    | some j =>
      change ∀ᵐ x ∂volume, ((compactTestToSobolev 1 _).val (sobolevFirstIndex j) x).im = 0
      rw [compactTestToSobolev_first_coordinate]
      filter_upwards [CompactSchwartzTest.toLp_ae 2
        (CompactSchwartzTest.coordinateDerivative j (CompactSchwartzTest.ofRealFunction f hs hc))] with x hx
      rw [hx]
      exact compactTest_real_first_derivative f hs hc j x
  apply Lp.ext
  filter_upwards [sobolevL2Conjugation_ae
    ((compactTestToSobolev 1 (CompactSchwartzTest.ofRealFunction f hs hc)).val β), hr] with x hx hy
  rw [hx]
  apply Complex.ext <;>
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, hy, neg_zero]

/-- The literal real compact test in the pre-existing real graph. -/
def realCompactTestToSobolev (f : Spatial.EuclideanSpace3 → ℝ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : SobolevRealWeakSpace 1 :=
  ⟨(compactTestToSobolev 1 (CompactSchwartzTest.ofRealFunction f hs hc)).val,
    compactTest_ofReal_mem_realGraph f hs hc⟩

@[simp] lemma realCompactTestToSobolev_toComplex (f : Spatial.EuclideanSpace3 → ℝ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    SobolevRealWeakSpace.toComplex (realCompactTestToSobolev f hs hc) =
      compactTestToSobolev 1 (CompactSchwartzTest.ofRealFunction f hs hc) := rfl

end Spatial.Analysis
