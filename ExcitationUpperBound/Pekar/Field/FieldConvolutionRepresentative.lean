import ExcitationUpperBound.Pekar.SmoothDensityDecay
import ExcitationUpperBound.Pekar.Field.ChosenField
import ExcitationUpperBound.Analysis.SmoothRieszDensityIdentification
import ExcitationUpperBound.Analysis.Riesz.RieszBoundedDensityBound
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

def pekarFieldConvolutionRepresentative (y : Spatial.EuclideanSpace3) : ℝ :=
  rieszBoundedDensityConvolution pekarSmoothDensity y

theorem pekarSmoothDensity_memLp_one : MemLp pekarSmoothDensity 1 volume :=
  (sobolevCoulombDensity_memLp_one pekarCenteredMinimizer).ae_eq pekarSmoothDensity_ae.symm

theorem pekarSmoothDensity_memLp_three : MemLp pekarSmoothDensity 3 volume :=
  (sobolevCoulombDensity_memLp_three pekarCenteredMinimizer).ae_eq pekarSmoothDensity_ae.symm

theorem pekarSmoothDensity_bounded : ∃ A : ℝ, 0 ≤ A ∧ ∀ x, |pekarSmoothDensity x| ≤ A := by
  obtain ⟨A,hA,hbound⟩ := pekarSmoothDensity_word_bounded []
  refine ⟨A,hA,?_⟩
  intro x
  simpa only [coordinateWordDerivative,List.map_nil,ContDiff.directionWordDerivative,Real.norm_eq_abs] using hbound x

theorem integrable_pekarFieldConvolution_integrand (y : Spatial.EuclideanSpace3) :
    Integrable (fun z => rieszKernelOne z*pekarSmoothDensity (y-z)) volume := by
  obtain ⟨A,_,hA⟩ := pekarSmoothDensity_bounded
  exact integrable_rieszBoundedDensityConvolution pekarSmoothDensity integrable_pekarSmoothDensity A hA y

/-- The ordinary real convolution agrees AE with the ORIGINAL chosen L2 field;
this identification uses actual compact tests and the actual dual Riesz limit. -/
theorem pekarChosenField_ae_convolution : pekarChosenField =ᵐ[volume]
    (fun y => (pekarFieldConvolutionRepresentative y:ℂ)) := by
  obtain ⟨A,_,hA⟩ := pekarSmoothDensity_bounded
  have he : rieszRealDensityValue pekarSmoothDensity pekarSmoothDensity_memLp_one
      pekarSmoothDensity_memLp_three=pekarChosenField :=
    rieszRealDensityValue_congr_ae pekarSmoothDensity (sobolevCoulombDensity pekarCenteredMinimizer)
      pekarSmoothDensity_memLp_one pekarSmoothDensity_memLp_three
      (sobolevCoulombDensity_memLp_one pekarCenteredMinimizer)
      (sobolevCoulombDensity_memLp_three pekarCenteredMinimizer) pekarSmoothDensity_ae
  have h := rieszRealDensityValue_ae_convolution pekarSmoothDensity pekarSmoothDensity_contDiff
    pekarSmoothDensity_memLp_one pekarSmoothDensity_memLp_three A hA
  rw [he] at h
  exact h

theorem memLp_pekarFieldConvolutionRepresentative_complex :
    MemLp (fun y => (pekarFieldConvolutionRepresentative y:ℂ)) 2 volume :=
  (Lp.memLp pekarChosenField).ae_eq pekarChosenField_ae_convolution

theorem pekarFieldConvolutionRepresentative_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |pekarFieldConvolutionRepresentative y| ≤ C := by
  obtain ⟨A,hA,hbound⟩ := pekarSmoothDensity_bounded
  let C := A*rieszNearKernelNormMass+(1/(2*Real.pi^2))*(∫ x, ‖pekarSmoothDensity x‖)
  have hnear := rieszNearKernelNormMass_nonneg
  have hint : 0 ≤ ∫ x, ‖pekarSmoothDensity x‖ := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨C,by dsimp only [C]; exact add_nonneg (mul_nonneg hA hnear) (mul_nonneg (by positivity) hint),?_⟩
  intro y
  have hb := rieszBoundedDensityConvolution_bound pekarSmoothDensity integrable_pekarSmoothDensity A hbound y
  change ‖pekarFieldConvolutionRepresentative y‖ ≤ C at hb
  simpa only [Real.norm_eq_abs] using hb

end Spatial.Analysis
