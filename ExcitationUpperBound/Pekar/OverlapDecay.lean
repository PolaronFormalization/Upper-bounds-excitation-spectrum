import ExcitationUpperBound.Pekar.Translations.TranslatedOverlap
import ExcitationUpperBound.Analysis.FiniteMeasureTranslationIntegralDecay
import ExcitationUpperBound.Pekar.Field.FieldWordDecay
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Homeomorph.Lemmas
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

/-- Decay of the actual smooth field, using its already proved source bound. -/
theorem pekarFieldConvolutionRepresentative_tendsto_zero :
    Tendsto pekarFieldConvolutionRepresentative (cocompact Spatial.EuclideanSpace3) (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := pekarFieldConvolutionRepresentative_word_decay []
  change ∀ y, |pekarFieldConvolutionRepresentative y| ≤ C/(1+‖y‖)^2 at hbound
  have h1 : Tendsto (fun y : Spatial.EuclideanSpace3 => 1+‖y‖)
      (cocompact Spatial.EuclideanSpace3) atTop :=
    tendsto_atTop_mono (fun y => by linarith only [norm_nonneg y]) tendsto_norm_cocompact_atTop
  have h2 : Tendsto (fun y : Spatial.EuclideanSpace3 => (1+‖y‖)^2)
      (cocompact Spatial.EuclideanSpace3) atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp h1
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun y => norm_nonneg _) (fun y => by simpa only [Real.norm_eq_abs] using hbound y)
    (h2.const_div_atTop C)

theorem pekarFieldSquareValue_tendsto_zero :
    Tendsto pekarFieldSquareValue (cocompact Spatial.EuclideanSpace3) (𝓝 0) := by
  change Tendsto (fun y : Spatial.EuclideanSpace3 => (pekarFieldConvolutionRepresentative y)^2)
    (cocompact Spatial.EuclideanSpace3) (𝓝 0)
  simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0)] using pekarFieldConvolutionRepresentative_tendsto_zero.pow 2

/-- The original overlap tends to zero at spatial infinity. The source's
proved global field bound dominates integration against the finite original
reference density; its mass is not normalized. -/
theorem pekarTranslatedOverlap_reference_tendsto_zero :
    Tendsto (pekarTranslatedOverlap (fieldDensityMeasure pekarChosenField))
      (cocompact Spatial.EuclideanSpace3) (𝓝 0) := by
  obtain ⟨A,L,hA,hL⟩ := pekarFieldSquareValue_bounded_lipschitz
  have h := finiteMeasure_translation_integral_tendsto_zero pekarFieldSquareValue hL.continuous (A:ℝ)
    (fun y => by simpa only [Real.norm_eq_abs] using hA y) pekarFieldSquareValue_tendsto_zero
    (fieldDensityMeasure pekarChosenField)
  exact h.congr' (Eventually.of_forall (fun q => (pekarTranslatedOverlap_eq_shift _ q).symm))

end Spatial.Analysis
