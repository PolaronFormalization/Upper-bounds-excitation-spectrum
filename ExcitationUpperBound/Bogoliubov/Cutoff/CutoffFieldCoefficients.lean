import ExcitationUpperBound.Analysis.CutoffRieszFieldCoefficients
import ExcitationUpperBound.Analysis.CutoffFieldReality
import ExcitationUpperBound.Analysis.RealFieldCoefficientRepresentation
import ExcitationUpperBound.Fock.NumberDampedElectronField
import ExcitationUpperBound.Trial.Electron.ElectronTranslationDerivatives

/-! Scalar Fock coefficients of the original cutoff field section and its
actual electron square-root response. The physical sign and factor 1/2
are derived from the existing Fourier convention. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
set_option maxHeartbeats 1000000
local notation "E" => Spatial.EuclideanSpace3
local notation "cv" => dilationAmplitude (2 * Real.pi)

theorem internalCutoffElectronField_coefficient
    (L : ℝ) (hL : 0 < L) (f : Spatial.OnePhonon)
    (ψ : E → ℂ) (hψ : MemLp ψ 3 (volume : Measure E)) (hf : f =ᵐ[volume] ψ)
    (u : PhononNumberFormGraph) (v : Spatial.Bosons.BosonicFockSpace) :
    residualElectronBasisCoefficient v
      (electronAnnihilationProduct pekarComplexInternalProjection 0
        (physicalInverseNormCutoffSmearing (-cv) L hL) f u +
       electronCreationProduct pekarComplexInternalProjection 0
        (physicalInverseNormCutoffSmearing (-cv) L hL) f u) =
      -hessianRieszProduct ψ hψ (sharpFourierCutoff L
        (pekarComplexInternalProjection (realFieldCoefficientVector v u))) := by
  let Y := electronAnnihilationProduct pekarComplexInternalProjection 0
      (physicalInverseNormCutoffSmearing (-cv) L hL) f u +
    electronCreationProduct pekarComplexInternalProjection 0
      (physicalInverseNormCutoffSmearing (-cv) L hL) f u
  apply Lp.ext
  filter_upwards [(innerSL ℂ v).coeFn_compLpL Y,
    electronFieldProduct_ae pekarComplexInternalProjection 0
      (physicalInverseNormCutoffSmearing (-cv) L hL) f u,
    hf, internalCutoffField_coefficient_ae L hL ψ hψ (realFieldCoefficientVector v u),
    Lp.coeFn_neg (hessianRieszProduct ψ hψ (sharpFourierCutoff L
      (pekarComplexInternalProjection (realFieldCoefficientVector v u))))]
    with x hcoeff hfield hψx hR hneg
  change residualElectronBasisCoefficient v Y x = ⟪v, Y x⟫_ℂ at hcoeff
  change residualElectronBasisCoefficient v Y x = _
  rw [hcoeff, hfield, inner_smul_right, hψx, hneg, Pi.neg_apply]
  simp only [transformedTranslatedSmearing, add_zero]
  rw [← realFieldCoefficientVector_pairing_of_real v u _
    (internalCutoffSmearing_conjugation (-cv) L hL x)]
  exact hR

local notation "S" => pekarReducedInverseSquareRoot pekarCenteredMinimizer
  pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy pekarHessianRealProfile
  pekarHessianRealProfile_contDiff pekarHessianRealProfile_pos pekarHessianRealProfile_ae
local notation "ψ₀" => pekarCenteredMinimizer.val (SobolevMultiIndex.zero 1)

/-- Each actual scalar Fock coefficient of sqrt(R)Φ(Π₁h_L)(ψ⊗u)
is exactly -A_L w/2. -/
theorem pekarCutoffField_response_coefficient {I : Type*}
    (b : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace) (L : ℝ) (hL : 0 < L)
    (u : PhononNumberFormGraph) (i : I) :
    (electronCoefficientUnitary b).symm
      (electronOperatorAmplification b S
        (electronAnnihilationProduct pekarComplexInternalProjection 0
          (physicalInverseNormCutoffSmearing (-cv) L hL) ψ₀ u +
         electronCreationProduct pekarComplexInternalProjection 0
          (physicalInverseNormCutoffSmearing (-cv) L hL) ψ₀ u)) i =
      (-1/2 : ℂ) • pekarCutoffResponseFactor L (realFieldCoefficientVector (b i) u) := by
  rw [electronOperatorAmplification_coordinates, electronCoefficientUnitary_symm_coordinate,
    internalCutoffElectronField_coefficient L hL ψ₀ pekarCenteredRepresentative
      pekarCenteredRepresentative_memLp_three pekarCenteredRepresentative_ae u (b i), map_neg]
  change -S (hessianRieszProduct pekarCenteredRepresentative pekarCenteredRepresentative_memLp_three
    (sharpFourierCutoff L (pekarComplexInternalProjection (realFieldCoefficientVector (b i) u)))) = _
  rw [pekarCutoffResponseFactor, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    pekarCenteredResponseFactor, pekarResponseFactor_apply, smul_smul]
  norm_num

end Spatial.Analysis
