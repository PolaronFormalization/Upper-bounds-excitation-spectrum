import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeDerivative
import ExcitationUpperBound.Analysis.Radial.OddSobolevRestriction

/-! The translation mode is an actual original H¹ vector. Its odd reflection
condition therefore places its restriction in the actual H¹₀ closure. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

private lemma unit_word_memLp (w : List (Fin 3)) :
    MemLp (coordinateWordDerivative w pekarUnitChoquardRepresentative) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (pekarUnitChoquard_word_contDiff w).continuous.aestronglyMeasurable).mpr
  simpa only [pow_zero, one_mul] using
    integrable_pekarUnitChoquard_word_polynomial_moment w 0

private lemma unit_word_axis_memLp (j k : Fin 3) :
    MemLp (fun x => fderiv ℝ (coordinateWordDerivative [j] pekarUnitChoquardRepresentative)
      x (momentumAxis k)) 2 volume := by
  simpa only [coordinateWordDerivative, List.map_cons, List.map_nil,
    ContDiff.directionWordDerivative] using unit_word_memLp [k, j]

private def unit_first_sobolev (j : Fin 3) : SobolevWeakSpace 1 :=
  sobolevOrderOneOfWeakDerivatives
    ((unit_word_memLp [j]).toLp (coordinateWordDerivative [j] pekarUnitChoquardRepresentative))
    (fun k => (unit_word_axis_memLp j k).toLp (fun x =>
      fderiv ℝ (coordinateWordDerivative [j] pekarUnitChoquardRepresentative) x (momentumAxis k)))
    (smooth_memLp_weakDerivative_inner _ (pekarUnitChoquard_word_contDiff [j])
      (unit_word_memLp [j]) (unit_word_axis_memLp j))

private lemma unit_first_sobolev_ae (j : Fin 3) :
    (unit_first_sobolev j).val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      coordinateWordDerivative [j] pekarUnitChoquardRepresentative := by
  rw [show (unit_first_sobolev j).val (SobolevMultiIndex.zero 1) =
    (unit_word_memLp [j]).toLp (coordinateWordDerivative [j] pekarUnitChoquardRepresentative)
    from sobolevOrderOneCoordinates_zero _ _]
  exact (unit_word_memLp [j]).coeFn_toLp

def positiveHalfSpaceModeSobolev (n : Spatial.EuclideanSpace3) : SobolevWeakSpace 1 :=
  ∑ j : Fin 3, (-(n j : ℂ)) • unit_first_sobolev j

lemma positiveHalfSpaceModeSobolev_zeroth_ae (n : Spatial.EuclideanSpace3) :
    (positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      (fun x => -fderiv ℝ pekarUnitChoquardRepresentative x n) := by
  have hz : (positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1) =
      ∑ j : Fin 3, (-(n j : ℂ)) • (unit_first_sobolev j).val (SobolevMultiIndex.zero 1) := by
    change sobolevCoordinateCLM 1 (SobolevMultiIndex.zero 1) (positiveHalfSpaceModeSobolev n) = _
    simp only [positiveHalfSpaceModeSobolev, map_sum, map_smul, sobolevCoordinateCLM_apply]
  rw [hz]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun j : Fin 3 => (-(n j : ℂ)) • (unit_first_sobolev j).val (SobolevMultiIndex.zero 1)),
    ae_all_iff.mpr (fun j : Fin 3 => Lp.coeFn_smul (-(n j : ℂ))
      ((unit_first_sobolev j).val (SobolevMultiIndex.zero 1))),
    ae_all_iff.mpr unit_first_sobolev_ae] with x hsum hs hd
  rw [hsum]
  simp only [Finset.sum_apply, Pi.smul_apply] at hs ⊢
  simp_rw [hs, hd]
  have hn : (∑ j : Fin 3, n j • momentumAxis j) = n := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, momentumAxis]
      using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr n
  have hFD : fderiv ℝ pekarUnitChoquardRepresentative x n =
      ∑ j : Fin 3, n j • fderiv ℝ pekarUnitChoquardRepresentative x (momentumAxis j) := by
    calc
      _ = fderiv ℝ pekarUnitChoquardRepresentative x
          (∑ j : Fin 3, n j • momentumAxis j) := congrArg _ hn.symm
      _ = _ := by rw [map_sum]; simp only [map_smul]
  rw [hFD, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.real_smul, smul_eq_mul, neg_mul]
  rfl

lemma positiveHalfSpaceModeSobolev_odd (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    sobolevOrthogonalIsometry (normalReflection n) (positiveHalfSpaceModeSobolev n) =
      -positiveHalfSpaceModeSobolev n := by
  apply sobolevWeakSpace_zeroth_injective 1
  change (sobolevOrthogonalIsometry (normalReflection n) (positiveHalfSpaceModeSobolev n)).val
      (SobolevMultiIndex.zero 1) =
    (-positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1)
  rw [sobolevOrthogonalIsometry_zero]
  apply Lp.ext
  have ha := (measurePreserving_spatialOrthogonal (normalReflection n)).quasiMeasurePreserving.ae
    (positiveHalfSpaceModeSobolev_zeroth_ae n)
  have hnz : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [orthogonalPullback_ae (normalReflection n)
      ((positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1)),
    ha, positiveHalfSpaceModeSobolev_zeroth_ae n,
    Lp.coeFn_neg ((positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1)), hnz]
    with x hp hy hx hneg hx0
  change _ = (-((positiveHalfSpaceModeSobolev n).val (SobolevMultiIndex.zero 1))) x
  rw [hp, hy, hneg]
  simp only [Pi.neg_apply]
  rw [hx]
  have hs0 : normalReflection n x ≠ 0 := by
    intro hs
    have he := (normalReflection n).norm_map x
    rw [hs, norm_zero] at he
    exact hx0 (norm_eq_zero.mp he.symm)
  rw [← positiveHalfSpaceModeProfile_eq_neg_derivative n hs0,
    ← positiveHalfSpaceModeProfile_eq_neg_derivative n hx0,
    positiveHalfSpaceModeProfile_odd n hn, Complex.ofReal_neg]

lemma positiveHalfSpaceModeSobolev_mem_zeroBoundary (n : Spatial.EuclideanSpace3)
    (hn : ‖n‖ = 1) :
    halfSpaceSobolevRestriction n (positiveHalfSpaceModeSobolev n) ∈
      halfSpaceZeroBoundaryGraph n :=
  odd_sobolev_restriction_mem_zeroBoundaryGraph n hn _ (positiveHalfSpaceModeSobolev_odd n hn)

end Spatial.Analysis
