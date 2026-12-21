import ExcitationUpperBound.Trial.ContractedFieldTaylor
import ExcitationUpperBound.Analysis.Riesz.RieszCrossFieldAdjoint

/-! Exact complex adjoint identification of the contracted physical cross field. -/

noncomputable section

namespace Spatial

open Analysis MeasureTheory
open scoped InnerProductSpace

theorem pekarCenteredMinimizer_real_ae :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1) x).im = 0 :=
  SobolevRealWeakSpace.coordinate_ae_real pekarCenteredRealMinimizer (SobolevMultiIndex.zero 1)

theorem pekarTranslatedElectron_real_ae (y : Spatial.EuclideanSpace3) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ((sobolevTranslation 1 y pekarCenteredMinimizer).val (SobolevMultiIndex.zero 1) x).im = 0 := by
  have hp := (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) y).quasiMeasurePreserving.ae
    pekarCenteredMinimizer_real_ae
  filter_upwards [lpTranslation_ae 2 y (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)), hp]
    with x ht hr
  change ((lpTranslation 2 y (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))) x).im = 0
  rw [ht]
  exact hr

/-- The full adjoint contraction of the actual ψ I₁ operator gives C_y.
This fixes the physical negative interaction coefficient without assuming
an equality of formal singular smearing functions. -/
theorem pekarElectronCrossField_adjoint (y : Spatial.EuclideanSpace3) :
    (hessianRieszProduct pekarCenteredRepresentative pekarCenteredRepresentative_memLp_three).adjoint
      (lpTranslation 2 (-y) (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1))) =
      pekarElectronCrossField y := by
  have he := hessianRieszProduct_congr_ae
    (pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)) pekarCenteredRepresentative
    (sobolev_memLp_three pekarCenteredMinimizer) pekarCenteredRepresentative_memLp_three
    pekarCenteredRepresentative_ae
  rw [← he]
  exact hessianRieszProduct_adjoint_crossDensity pekarCenteredMinimizer
    (sobolevTranslation 1 (-y) pekarCenteredMinimizer)
    pekarCenteredMinimizer_real_ae (pekarTranslatedElectron_real_ae (-y))

theorem pekarElectronCrossField_real_ae (y : Spatial.EuclideanSpace3) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), (pekarElectronCrossField y x).im = 0 :=
  sobolevCrossDensityField_real_ae _ _

theorem pekarContractedField_real_ae (y : Spatial.EuclideanSpace3) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), (pekarContractedField y x).im = 0 := by
  filter_upwards [Lp.coeFn_sub ((pekarElectronAutocorrelation y).re • pekarChosenField)
      (pekarElectronCrossField y),
    Lp.coeFn_smul (pekarElectronAutocorrelation y).re pekarChosenField,
    pekarDensityField_real_ae pekarCenteredMinimizer,
    pekarElectronCrossField_real_ae y] with x hs hm hφ hC
  change (pekarChosenField x).im = 0 at hφ
  change (( (pekarElectronAutocorrelation y).re • pekarChosenField - pekarElectronCrossField y) x).im = 0
  rw [hs]
  simp only [Pi.sub_apply]
  rw [hm]
  simp only [Pi.smul_apply, Complex.sub_im, Complex.smul_im, hφ, hC, smul_zero, sub_self]

/-- The corresponding element of the actual real one-phonon Hilbert space. -/
def pekarContractedRealField (y : Spatial.EuclideanSpace3) : RealOnePhonon :=
  Complex.reCLM.compLpL 2 volume (pekarContractedField y)

theorem pekarContractedRealField_inclusion (y : Spatial.EuclideanSpace3) :
    hessianRealFieldInclusion (pekarContractedRealField y) = pekarContractedField y := by
  apply Lp.ext
  filter_upwards [hessianRealFieldInclusion_ae (pekarContractedRealField y),
    Complex.reCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure Spatial.EuclideanSpace3))
      (pekarContractedField y), pekarContractedField_real_ae y] with x hi hr him
  change pekarContractedRealField y x = (pekarContractedField y x).re at hr
  rw [hi, hr]
  apply Complex.ext
  · rfl
  · exact him.symm

end Spatial
