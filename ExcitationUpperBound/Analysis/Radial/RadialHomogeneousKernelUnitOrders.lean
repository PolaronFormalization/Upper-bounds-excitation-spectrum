import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelDilationDomain
import ExcitationUpperBound.Analysis.Sobolev.SobolevCoefficientDerivatives
import ExcitationUpperBound.Analysis.Sobolev.SobolevCoordinateCriterion

/-! The actual unit Q belongs to every original H^m graph. Coordinate
classes come from proved ordinary derivative L² moments; adjacent weak
identities follow from the already proved compact-test integration by parts. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

lemma pekarUnitChoquard_coefficient_memLp {m : ℕ} (β : SobolevMultiIndex m) :
    MemLp (sobolevCoefficientDerivative β pekarUnitChoquardRepresentative) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (contDiff_sobolevCoefficientDerivative β pekarUnitChoquardRepresentative_contDiff).continuous.aestronglyMeasurable).mpr
  simpa only [pow_zero, one_mul, sobolevCoefficientDerivative] using
    integrable_pekarUnitChoquard_word_polynomial_moment β.word 0

private def unit_coefficient_class {m : ℕ} (β : SobolevMultiIndex m) : Spatial.OnePhonon :=
  (pekarUnitChoquard_coefficient_memLp β).toLp
    (sobolevCoefficientDerivative β pekarUnitChoquardRepresentative)

private lemma unit_coefficient_class_ae {m : ℕ} (β : SobolevMultiIndex m) :
    unit_coefficient_class β =ᵐ[volume] sobolevCoefficientDerivative β pekarUnitChoquardRepresentative :=
  (pekarUnitChoquard_coefficient_memLp β).coeFn_toLp

private lemma unit_coefficient_direction_memLp {m : ℕ} (β : SobolevMultiIndex m) (j : Fin 3) :
    MemLp (fun x => fderiv ℝ (sobolevCoefficientDerivative β pekarUnitChoquardRepresentative) x
      (momentumAxis j)) 2 volume := by
  have hc : Continuous (fun x => fderiv ℝ (sobolevCoefficientDerivative β pekarUnitChoquardRepresentative) x
      (momentumAxis j)) :=
    ((contDiff_sobolevCoefficientDerivative β pekarUnitChoquardRepresentative_contDiff).continuous_fderiv
      (by simp)).clm_apply continuous_const
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  simpa only [pow_zero, one_mul, coordinateWordDerivative, List.map_cons,
    ContDiff.directionWordDerivative, sobolevCoefficientDerivative] using
    integrable_pekarUnitChoquard_word_polynomial_moment (j :: β.word) 0

private def unit_order_coordinates (m : ℕ) : SobolevAmbient m :=
  WithLp.toLp 2 (fun β : SobolevMultiIndex m => unit_coefficient_class β)

private lemma unit_order_coordinates_mem (m : ℕ) : unit_order_coordinates m ∈ sobolevWeakGraph m := by
  apply mem_sobolevWeakGraph_of_adjacent_identities
  intro β j horder φ
  have hD := unit_coefficient_direction_memLp β
  have hi := smooth_memLp_weakDerivative_inner
    (sobolevCoefficientDerivative β pekarUnitChoquardRepresentative)
    (contDiff_sobolevCoefficientDerivative β pekarUnitChoquardRepresentative_contDiff)
    (pekarUnitChoquard_coefficient_memLp β) hD j φ
  have hclass : unit_coefficient_class (β.increment j horder) =
      (hD j).toLp (fun x => fderiv ℝ (sobolevCoefficientDerivative β pekarUnitChoquardRepresentative) x
        (momentumAxis j)) := by
    apply Lp.ext
    filter_upwards [unit_coefficient_class_ae (β.increment j horder), (hD j).coeFn_toLp] with x hx hy
    rw [hx, hy]
    exact congrFun (coordinate_sobolevCoefficientDerivative β pekarUnitChoquardRepresentative_contDiff j horder).symm x
  change ⟪CompactSchwartzTest.toLp 2 φ, unit_coefficient_class (β.increment j horder)⟫_ℂ =
    -⟪CompactSchwartzTest.toLp 2 (CompactSchwartzTest.coordinateDerivative j φ), unit_coefficient_class β⟫_ℂ
  rw [hclass]
  exact hi

/-- The same actual unit-Choquard function in the original H^m graph. -/
def pekarUnitChoquardOrder (m : ℕ) : SobolevWeakSpace m :=
  ⟨unit_order_coordinates m, unit_order_coordinates_mem m⟩

lemma pekarUnitChoquardOrder_coordinate_ae {m : ℕ} (β : SobolevMultiIndex m) :
    (pekarUnitChoquardOrder m).val β =ᵐ[volume]
      sobolevCoefficientDerivative β pekarUnitChoquardRepresentative :=
  unit_coefficient_class_ae β

lemma pekarUnitChoquardOrder_zeroth_ae (m : ℕ) :
    (pekarUnitChoquardOrder m).val (SobolevMultiIndex.zero m) =ᵐ[volume] pekarUnitChoquardRepresentative := by
  simpa only [sobolevCoefficientDerivative_zero] using
    pekarUnitChoquardOrder_coordinate_ae (SobolevMultiIndex.zero m)

lemma pekarUnitChoquardOrder_zero (m : ℕ) :
    (pekarUnitChoquardOrder m).val (SobolevMultiIndex.zero m) =
      pekarUnitChoquard.val (SobolevMultiIndex.zero 1) :=
  Lp.ext ((pekarUnitChoquardOrder_zeroth_ae m).trans pekarUnitChoquard_zeroth_ae.symm)

end Spatial.Analysis
