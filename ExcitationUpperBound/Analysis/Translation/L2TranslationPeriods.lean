import ExcitationUpperBound.Analysis.FiniteMeasureTranslationSeparation
import StrongCoupling.Spatial.Probability.FiniteCutoffExtraction
import StrongCoupling.Spatial.Probability.FiniteBoundedLipschitzDistance
import ExcitationUpperBound.Pekar.Field.ChosenField
noncomputable section
namespace Spatial.Analysis

/-- A nonzero original L2 class cannot have a nonzero translation period.
Its finite Born measure supplies the source period exclusion. -/
theorem lpTranslation_no_nonzero_period (f : Spatial.OnePhonon) (hf : f ≠ 0)
    (q : Spatial.EuclideanSpace3) (hperiod : lpTranslation 2 q f=f) : q=0 := by
  have hμ : fieldDensityMeasure f ≠ 0 := by
    intro hz
    have hm := fieldDensityMeasure_mass f
    rw [hz] at hm
    have hp : 0 < ‖f‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
    change (0:ℝ)=‖f‖^2 at hm
    linarith only [hm,hp]
  apply finiteMeasure_no_translation_period (fieldDensityMeasure f) hμ q
  exact (fieldDensityMeasure_translation f q).symm.trans (congrArg fieldDensityMeasure hperiod)

end Spatial.Analysis
