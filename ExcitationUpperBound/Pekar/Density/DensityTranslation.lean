import ExcitationUpperBound.Analysis.Riesz.RieszTranslationCovariance
import ExcitationUpperBound.Pekar.Translations.Translation

/-! Literal density and field covariance for original H¹ translations.
The density classes are identified by their actual representatives before
using the audited dual Riesz covariance. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Spatial.Analysis

private lemma densityTranslation_sixFifths_coe :
    ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← densityTranslation_sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

lemma sobolevCoulombDensity_translation_ae (a : Spatial.EuclideanSpace3)
    (u : SobolevWeakSpace 1) :
    sobolevCoulombDensity (sobolevTranslation 1 a u) =ᵐ[volume]
      (fun x => sobolevCoulombDensity u (x - a)) := by
  filter_upwards [lpTranslation_ae 2 a (u.val (SobolevMultiIndex.zero 1))] with x hx
  change ‖lpTranslation 2 a (u.val (SobolevMultiIndex.zero 1)) x‖ ^ 2 =
    ‖u.val (SobolevMultiIndex.zero 1) (x - a)‖ ^ 2
  rw [hx]

/-- The actual Pekar density field transforms by the original L² translation. -/
theorem pekarDensityField_translation (a : Spatial.EuclideanSpace3)
    (u : SobolevWeakSpace 1) :
    pekarDensityField (sobolevTranslation 1 a u) = lpTranslation 2 a (pekarDensityField u) := by
  let A := ((sobolevCoulombDensity_memLp_sixFifths (sobolevTranslation 1 a u)).ofReal (K := ℂ)).toLp
    (fun x => (sobolevCoulombDensity (sobolevTranslation 1 a u) x : ℂ))
  let B := ((sobolevCoulombDensity_memLp_sixFifths u).ofReal (K := ℂ)).toLp
    (fun x => (sobolevCoulombDensity u x : ℂ))
  have hA : A =ᵐ[volume] (fun x => (sobolevCoulombDensity (sobolevTranslation 1 a u) x : ℂ)) :=
    MemLp.coeFn_toLp _
  have hB : B =ᵐ[volume] (fun x => (sobolevCoulombDensity u x : ℂ)) := MemLp.coeFn_toLp _
  have hclass : A = lpTranslation (6 / 5) a B := by
    apply Lp.ext
    have hpull := (measurePreserving_sub_right
      (volume : Measure Spatial.EuclideanSpace3) a).quasiMeasurePreserving.ae hB
    filter_upwards [hA, lpTranslation_ae (6 / 5) a B, hpull,
      sobolevCoulombDensity_translation_ae a u] with x ha ht hb hρ
    change A x = (sobolevCoulombDensity (sobolevTranslation 1 a u) x : ℂ) at ha
    change lpTranslation (6 / 5) a B x = B (x - a) at ht
    change B (x - a) = (sobolevCoulombDensity u (x - a) : ℂ) at hb
    rw [ha, ht, hb]
    exact congrArg (fun r : ℝ => (r : ℂ)) hρ
  change rieszDualSobolevOperator A = lpTranslation 2 a (rieszDualSobolevOperator B)
  rw [hclass, rieszDualSobolevOperator_translation]

end Spatial.Analysis
