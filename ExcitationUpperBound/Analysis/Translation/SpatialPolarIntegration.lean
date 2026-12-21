import ExcitationUpperBound.Analysis.Translation.SpatialPolarImage
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The chart-domain change of variables for `lem:v5-lib-polar`, on the actual
three-dimensional Euclidean volume. The excluded cut is null by containment
in a proper coordinate kernel. Iterated scalar integrals remain a separate
finite-product transport step. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Spatial.Analysis

lemma volume_spatialPolarCut : (volume : Measure Spatial.EuclideanSpace3) spatialPolarCut = 0 := by
  let T : Spatial.EuclideanSpace3 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hproper : T.toLinearMap.ker ≠ ⊤ := by
    intro htop
    have hv : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ T.toLinearMap.ker := by
      rw [htop]
      trivial
    have he := LinearMap.mem_ker.mp hv
    have hfalse : (1 : ℝ) = 0 := by simpa [T] using he
    exact one_ne_zero hfalse
  have hnull := MeasureTheory.Measure.addHaar_submodule (volume : Measure Spatial.EuclideanSpace3)
    T.toLinearMap.ker hproper
  apply measure_mono_null _ hnull
  intro x hx
  change T x = 0
  exact hx.1

lemma volume_restrict_spatialPolarImage :
    (volume : Measure Spatial.EuclideanSpace3).restrict
      (spatialPolarChart '' spatialPolarDomain) = volume := by
  rw [image_spatialPolarChart]
  apply Measure.restrict_eq_self_of_ae_mem
  apply ae_iff.mpr
  simp only [mem_compl_iff, not_not]
  change (volume : Measure Spatial.EuclideanSpace3) spatialPolarCut = 0
  exact volume_spatialPolarCut

private lemma spatialPolar_hasFDerivWithinAt (p : Spatial.EuclideanSpace3)
    (hp : p ∈ spatialPolarDomain) :
    HasFDerivWithinAt spatialPolarChart (spatialPolarDerivative p) spatialPolarDomain p :=
  (hasFDerivAt_spatialPolarChart hp).hasFDerivWithinAt

/-- The nonnegative source formula, inherited from the general Jacobian endpoint.
The library endpoint even permits integrands without a measurability hypothesis. -/
theorem lintegral_spatialPolarChart (F : Spatial.EuclideanSpace3 → ℝ≥0∞) :
    (∫⁻ x, F x ∂(volume : Measure Spatial.EuclideanSpace3)) =
      ∫⁻ p in spatialPolarDomain, ENNReal.ofReal ((p 0) ^ 2) * F (spatialPolarChart p) := by
  calc
    (∫⁻ x, F x ∂(volume : Measure Spatial.EuclideanSpace3)) =
        ∫⁻ x in spatialPolarChart '' spatialPolarDomain, F x := by
      rw [volume_restrict_spatialPolarImage]
    _ = ∫⁻ p in spatialPolarDomain,
        ENNReal.ofReal |(spatialPolarDerivative p).det| * F (spatialPolarChart p) :=
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        isOpen_spatialPolarDomain.measurableSet spatialPolar_hasFDerivWithinAt
        injOn_spatialPolarChart F
    _ = _ := by
      apply setLIntegral_congr_fun isOpen_spatialPolarDomain.measurableSet
      intro p hp
      dsimp only
      rw [show |(spatialPolarDerivative p).det| = (p 0) ^ 2 from
        abs_det_spatialPolarDerivative hp]

/-- Full-space complex integrability is equivalent to integrability with the
actual radial Jacobian on the chart domain. -/
theorem integrable_spatialPolarChart_iff (F : Spatial.EuclideanSpace3 → ℂ) :
    Integrable F (volume : Measure Spatial.EuclideanSpace3) ↔
      IntegrableOn (fun p => ((p 0) ^ 2 : ℝ) • F (spatialPolarChart p))
        spatialPolarDomain volume := by
  have he := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    isOpen_spatialPolarDomain.measurableSet spatialPolar_hasFDerivWithinAt
    injOn_spatialPolarChart F
  change Integrable F ((volume : Measure Spatial.EuclideanSpace3).restrict
    (spatialPolarChart '' spatialPolarDomain)) ↔ _ at he
  rw [volume_restrict_spatialPolarImage] at he
  apply he.trans
  apply integrableOn_congr_fun _ isOpen_spatialPolarDomain.measurableSet
  intro p hp
  dsimp only
  rw [show |(spatialPolarDerivative p).det| = (p 0) ^ 2 from
    abs_det_spatialPolarDerivative hp]

/-- The complex source formula; integrable inputs are covered by the preceding
integrability equivalence. As in the library, this also holds for totalized integrals. -/
theorem integral_spatialPolarChart (F : Spatial.EuclideanSpace3 → ℂ) :
    (∫ x, F x ∂(volume : Measure Spatial.EuclideanSpace3)) =
      ∫ p in spatialPolarDomain, ((p 0) ^ 2 : ℝ) • F (spatialPolarChart p) := by
  calc
    (∫ x, F x ∂(volume : Measure Spatial.EuclideanSpace3)) =
        ∫ x in spatialPolarChart '' spatialPolarDomain, F x := by
      rw [volume_restrict_spatialPolarImage]
    _ = ∫ p in spatialPolarDomain,
        |(spatialPolarDerivative p).det| • F (spatialPolarChart p) :=
      integral_image_eq_integral_abs_det_fderiv_smul volume
        isOpen_spatialPolarDomain.measurableSet spatialPolar_hasFDerivWithinAt
        injOn_spatialPolarChart F
    _ = _ := by
      apply setIntegral_congr_fun isOpen_spatialPolarDomain.measurableSet
      intro p hp
      dsimp only
      rw [show |(spatialPolarDerivative p).det| = (p 0) ^ 2 from
        abs_det_spatialPolarDerivative hp]

end Spatial.Analysis
