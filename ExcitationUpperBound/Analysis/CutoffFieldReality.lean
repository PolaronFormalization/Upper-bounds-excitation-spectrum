import ExcitationUpperBound.Bogoliubov.Cutoff.CutoffResponseReal
import StrongCoupling.Spatial.Energy.FullSpaceMomentumProductCore

/-! Reality of the actual translated and projected physical cutoff field. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis
open Spatial.Bosons
local notation "E" => Spatial.EuclideanSpace3

theorem physicalInverseNormCutoffSmearing_conjugation (c L : ℝ) (hL : 0 < L) :
    sobolevL2Conjugation (physicalInverseNormCutoffSmearing c L hL) =
      physicalInverseNormCutoffSmearing c L hL := by
  apply (physicalFourierUnitary (H := ℂ)).injective
  rw [physicalFourier_conjugation_reflection, physicalInverseNormCutoffSmearing,
    LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  have hc := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae
    (sobolevL2Conjugation_ae (SpatialInteraction.cutoffFormFactorL2 c L hL))
  have hf := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae
    (SpatialInteraction.cutoffFormFactorL2_ae c L hL)
  filter_upwards [physicalFourierReflection_ae
      (sobolevL2Conjugation (SpatialInteraction.cutoffFormFactorL2 c L hL)), hc, hf,
    SpatialInteraction.cutoffFormFactorL2_ae c L hL] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  simp only [SpatialInteraction.cutoffFormFactor, SpatialInteraction.fiberFormFactor,
    norm_neg, Complex.star_def, Complex.conj_ofReal]

theorem lpTranslation_conjugation_of_real (f : Spatial.OnePhonon)
    (hf : sobolevL2Conjugation f = f) (a : E) :
    sobolevL2Conjugation (lpTranslation 2 a f) = lpTranslation 2 a f := by
  have hc := sobolevL2Conjugation_ae f
  rw [hf] at hc
  have hp := (measurePreserving_sub_right (volume : Measure E) a).quasiMeasurePreserving.ae hc
  apply Lp.ext
  filter_upwards [sobolevL2Conjugation_ae (lpTranslation 2 a f), lpTranslation_ae 2 a f, hp]
    with x hx ht hr
  rw [hx, ht, ← hr]

theorem pekarComplexInternalProjection_conjugation_of_real (f : Spatial.OnePhonon)
    (hf : sobolevL2Conjugation f = f) :
    sobolevL2Conjugation (pekarComplexInternalProjection f) = pekarComplexInternalProjection f := by
  have he := realFieldInclusion_realPart_of_conjugation f hf
  rw [← he, ← pekarRealInternalProjection_inclusion,
    sobolevL2Conjugation_realFieldInclusion]

/-- Every electron-center smearing in the actual internal cutoff interaction is real. -/
theorem internalCutoffSmearing_conjugation (c L : ℝ) (hL : 0 < L) (x : E) :
    sobolevL2Conjugation (pekarComplexInternalProjection
      (lpTranslation 2 x (physicalInverseNormCutoffSmearing c L hL))) =
      pekarComplexInternalProjection (lpTranslation 2 x (physicalInverseNormCutoffSmearing c L hL)) :=
  pekarComplexInternalProjection_conjugation_of_real _
    (lpTranslation_conjugation_of_real _ (physicalInverseNormCutoffSmearing_conjugation c L hL) x)

end Spatial.Analysis
