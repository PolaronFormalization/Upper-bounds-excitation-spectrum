import ExcitationUpperBound.Pekar.Field.FieldSquareL2
import ExcitationUpperBound.Analysis.Translation.L2TranslationPeriods
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- The source overlap is the real original L2 pairing of phi squared with
its translate; the sign comes from the native translated-measure convention. -/
theorem pekarTranslatedOverlap_reference_inner (q : Spatial.EuclideanSpace3) :
    (inner ℂ pekarFieldSquareL2 (lpTranslation 2 (-q) pekarFieldSquareL2)).re=
      pekarTranslatedOverlap (fieldDensityMeasure pekarChosenField) q := by
  have hi := L2.integrable_inner (𝕜 := ℂ) pekarFieldSquareL2 (lpTranslation 2 (-q) pekarFieldSquareL2)
  have he : inner ℂ pekarFieldSquareL2 (lpTranslation 2 (-q) pekarFieldSquareL2)=
      ∫ y : Spatial.EuclideanSpace3, inner ℂ (pekarFieldSquareL2 y) (lpTranslation 2 (-q) pekarFieldSquareL2 y) :=
    L2.inner_def _ _
  have hre : (inner ℂ pekarFieldSquareL2 (lpTranslation 2 (-q) pekarFieldSquareL2)).re=
      ∫ y : Spatial.EuclideanSpace3, (inner ℂ (pekarFieldSquareL2 y) (lpTranslation 2 (-q) pekarFieldSquareL2 y)).re :=
    (congrArg Complex.re he).trans (integral_re hi).symm
  refine hre.trans ?_
  rw [pekarTranslatedOverlap_eq_shift,integral_pekarReferenceMeasure]
  apply integral_congr_ae
  have hp := (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) (-q)).quasiMeasurePreserving.ae
    pekarFieldSquareL2_ae
  filter_upwards [pekarFieldSquareL2_ae,lpTranslation_ae 2 (-q) pekarFieldSquareL2,hp] with y hy ht hz
  rw [ht,hz,hy]
  simp only [RCLike.inner_apply',Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,sub_neg_eq_add]
  change pekarFieldSquareValue y*pekarFieldSquareValue (y+q)=
    pekarFieldSquareValue (y+q)*(pekarFieldConvolutionRepresentative y)^2
  unfold pekarFieldSquareValue
  ring

/-- Exact source overlap defect, with its sharp factor one half. -/
theorem pekarTranslatedOverlap_reference_defect (q : Spatial.EuclideanSpace3) :
    pekarFieldFourthMoment-pekarTranslatedOverlap (fieldDensityMeasure pekarChosenField) q=
      (1/2)*‖pekarFieldSquareL2-lpTranslation 2 (-q) pekarFieldSquareL2‖^2 := by
  have h := norm_sub_sq (𝕜 := ℂ) pekarFieldSquareL2 (lpTranslation 2 (-q) pekarFieldSquareL2)
  change ‖pekarFieldSquareL2-lpTranslation 2 (-q) pekarFieldSquareL2‖^2=
    ‖pekarFieldSquareL2‖^2-2*(inner ℂ pekarFieldSquareL2 (lpTranslation 2 (-q) pekarFieldSquareL2)).re+
      ‖lpTranslation 2 (-q) pekarFieldSquareL2‖^2 at h
  rw [LinearIsometry.norm_map,pekarFieldSquareL2_norm_sq,pekarTranslatedOverlap_reference_inner] at h
  linarith only [h]

theorem pekarTranslatedOverlap_reference_le (q : Spatial.EuclideanSpace3) :
    pekarTranslatedOverlap (fieldDensityMeasure pekarChosenField) q ≤ pekarFieldFourthMoment := by
  have h := pekarTranslatedOverlap_reference_defect q
  nlinarith only [h,sq_nonneg ‖pekarFieldSquareL2-lpTranslation 2 (-q) pekarFieldSquareL2‖]

theorem pekarTranslatedOverlap_reference_zero :
    pekarTranslatedOverlap (fieldDensityMeasure pekarChosenField) 0=pekarFieldFourthMoment := by
  have h := pekarTranslatedOverlap_reference_defect 0
  simp only [neg_zero,lpTranslation_zero,sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero] at h
  linarith only [h]

theorem pekarTranslatedOverlap_reference_maximum_unique (q : Spatial.EuclideanSpace3)
    (hq : pekarTranslatedOverlap (fieldDensityMeasure pekarChosenField) q=pekarFieldFourthMoment) : q=0 := by
  have h := pekarTranslatedOverlap_reference_defect q
  rw [hq,sub_self] at h
  have hn : ‖pekarFieldSquareL2-lpTranslation 2 (-q) pekarFieldSquareL2‖^2=0 := by linarith only [h]
  have hp : lpTranslation 2 (-q) pekarFieldSquareL2=pekarFieldSquareL2 :=
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))).symm
  exact neg_eq_zero.mp (lpTranslation_no_nonzero_period pekarFieldSquareL2 pekarFieldSquareL2_ne_zero (-q) hp)

theorem pekarFieldFourthMoment_pos : 0 < pekarFieldFourthMoment := by
  rw [←pekarFieldSquareL2_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr pekarFieldSquareL2_ne_zero)

end Spatial.Analysis
