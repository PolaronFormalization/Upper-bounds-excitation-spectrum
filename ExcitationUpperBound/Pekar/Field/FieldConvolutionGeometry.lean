import ExcitationUpperBound.Pekar.Field.FieldConvolutionSmoothness
import ExcitationUpperBound.Pekar.Field.FieldOrthogonalCovariance
import ExcitationUpperBound.Analysis.Potential.CoulombPotentialPositivity
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem pekarFieldConvolutionRepresentative_pos (y : Spatial.EuclideanSpace3) :
    0 < pekarFieldConvolutionRepresentative y := by
  apply integral_pos_of_ae_pos_mul (hi := integrable_pekarFieldConvolution_integrand y)
  · filter_upwards [show ∀ᵐ z : Spatial.EuclideanSpace3 ∂volume, z ≠ 0 from by rw [ae_iff]; simp] with z hz
    exact rieszKernelOne_pos hz
  · exact Eventually.of_forall (fun z => (pekarSmoothDensity_pos (y-z)).le)
  · intro hz
    obtain ⟨z,hz⟩ := Filter.Eventually.exists hz
    have hp := pekarSmoothDensity_pos (y-z)
    change pekarSmoothDensity (y-z)=0 at hz
    linarith only [hp,hz]

theorem pekarFieldConvolutionRepresentative_orthogonal
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) (y : Spatial.EuclideanSpace3) :
    pekarFieldConvolutionRepresentative (U y)=pekarFieldConvolutionRepresentative y := by
  have hp := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae pekarChosenField_ae_convolution
  have ho := orthogonalPullback_ae U pekarChosenField
  rw [pekarChosenField_orthogonal U] at ho
  have hAE : (fun x => pekarFieldConvolutionRepresentative (U x)) =ᵐ[volume] pekarFieldConvolutionRepresentative := by
    filter_upwards [hp,ho,pekarChosenField_ae_convolution] with x hx ho hx0
    have he := hx.symm.trans (ho.symm.trans hx0)
    simpa only [Complex.ofReal_re] using congrArg Complex.re he
  have he := continuous_eq_of_ae_eq_volume
    (continuous_pekarFieldConvolutionRepresentative.comp U.continuous)
    continuous_pekarFieldConvolutionRepresentative hAE
  exact congrFun he y

theorem pekarFieldConvolutionRepresentative_radial (x y : Spatial.EuclideanSpace3) (hxy : ‖x‖=‖y‖) :
    pekarFieldConvolutionRepresentative x=pekarFieldConvolutionRepresentative y := by
  have h := pekarFieldConvolutionRepresentative_orthogonal (Submodule.reflection (ℝ ∙ (x-y))ᗮ) x
  rw [Submodule.reflection_sub hxy] at h
  exact h.symm

end Spatial.Analysis
