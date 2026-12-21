import ExcitationUpperBound.Pekar.Translations.TranslatedOverlap
import ExcitationUpperBound.Pekar.ReferenceDensityIntegrals
import ExcitationUpperBound.Pekar.AttractionPositive
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- The source square of the original smooth Pekar field, in native L2. -/
theorem memLp_pekarFieldSquareValue_complex :
    MemLp (fun y : Spatial.EuclideanSpace3 => (pekarFieldSquareValue y:ℂ)) 2 volume := by
  have hm : AEStronglyMeasurable (fun y : Spatial.EuclideanSpace3 => (pekarFieldSquareValue y:ℂ)) volume :=
    (Complex.continuous_ofReal.comp (pekarFieldConvolutionRepresentative_contDiff.continuous.pow 2)).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have he : (fun y : Spatial.EuclideanSpace3 => ‖(pekarFieldSquareValue y:ℂ)‖^2)=
      (fun y => (pekarFieldConvolutionRepresentative y)^4) := by
    funext y
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    unfold pekarFieldSquareValue
    ring
  rw [he]
  exact integrable_pekarField_fourth

def pekarFieldSquareL2 : Spatial.OnePhonon :=
  memLp_pekarFieldSquareValue_complex.toLp (fun y => (pekarFieldSquareValue y:ℂ))

theorem pekarFieldSquareL2_ae : pekarFieldSquareL2 =ᵐ[volume]
    fun y => (pekarFieldSquareValue y:ℂ) := MemLp.coeFn_toLp _

theorem pekarFieldSquareL2_norm_sq : ‖pekarFieldSquareL2‖^2=pekarFieldFourthMoment := by
  rw [l2_norm_sq (𝕜 := ℂ)]
  change (∫ y : Spatial.EuclideanSpace3, ‖pekarFieldSquareL2 y‖^2)=
    ∫ y : Spatial.EuclideanSpace3, (pekarFieldConvolutionRepresentative y)^4
  apply integral_congr_ae
  filter_upwards [pekarFieldSquareL2_ae] with y hy
  rw [hy,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  change ((pekarFieldConvolutionRepresentative y)^2)^2=(pekarFieldConvolutionRepresentative y)^4
  ring

private theorem trialReferenceField_mass_pos : 0 < ‖pekarChosenField‖^2 := by
  have hu : pekarCenteredMinimizer ≠ 0 := by
    intro hz
    have hm := pekarCenteredMinimizer_mass
    rw [hz] at hm
    simpa using hm
  exact pekarDensityField_norm_sq_pos pekarCenteredMinimizer hu

private theorem trialReferenceField_ne_zero : pekarChosenField ≠ 0 := by
  intro hz
  have hp := trialReferenceField_mass_pos
  rw [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hp
  exact (lt_irrefl _ hp)

theorem pekarFieldSquareL2_ne_zero : pekarFieldSquareL2 ≠ 0 := by
  intro hz
  have hzero := Lp.coeFn_zero ℂ 2 (volume : Measure Spatial.EuclideanSpace3)
  have hg := pekarFieldSquareL2_ae
  rw [hz] at hg
  have hphi : ∀ᵐ y : Spatial.EuclideanSpace3 ∂volume, pekarFieldConvolutionRepresentative y=0 := by
    filter_upwards [hg,hzero] with y hy h0
    have hs : (pekarFieldSquareValue y:ℂ)=0 := hy.symm.trans h0
    have hr : (pekarFieldConvolutionRepresentative y)^2=0 := by exact_mod_cast hs
    exact sq_eq_zero_iff.mp hr
  apply trialReferenceField_ne_zero
  apply Lp.ext
  filter_upwards [pekarChosenField_ae_convolution,hphi,hzero] with y hy hφ h0
  rw [hy,hφ,Complex.ofReal_zero,h0]
  rfl

end Spatial.Analysis
