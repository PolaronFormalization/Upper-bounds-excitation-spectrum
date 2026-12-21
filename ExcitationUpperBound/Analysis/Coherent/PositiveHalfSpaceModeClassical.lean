import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeNormal
import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelClassical

/-! The full-space classical equation follows from the already proved weak
equation for the actual H¹ translation mode. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem positiveHalfSpaceMode_classical_equation
    (n : Spatial.EuclideanSpace3) (x : Spatial.EuclideanSpace3) :
    -spatialClassicalLaplacian (positiveHalfSpaceModeRepresentative n) x +
        positiveHalfSpaceModeRepresentative n x =
      pekarUnitChoquardPotential x * positiveHalfSpaceModeRepresentative n x +
        (2 : ℂ) * (pekarUnitLinearizedCoulomb (positiveHalfSpaceModeSobolev n) x *
          pekarUnitChoquardRepresentative x) := by
  let h := positiveHalfSpaceModeSobolev n
  let P := positiveHalfSpaceModeRepresentative n
  let F : Spatial.EuclideanSpace3 → ℂ := fun y =>
    pekarUnitChoquardPotential y * P y +
      (2 : ℂ) * (pekarUnitLinearizedCoulomb h y * pekarUnitChoquardRepresentative y)
  have hC : Continuous (pekarUnitLinearizedCoulomb h) :=
    (coulombPotential_continuous_vanishes
      (sobolevCrossDensity_memLp_one pekarUnitChoquard h).ofReal
      (sobolevCrossDensity_memLp_three pekarUnitChoquard h).ofReal).1
  have hF : Continuous F :=
    (pekarUnitChoquardPotential_continuous.mul
      (positiveHalfSpaceModeRepresentative_contDiff n).continuous).add
      (continuous_const.mul (hC.mul
        pekarUnitChoquardRepresentative_contDiff.continuous))
  have hu : h.val (SobolevMultiIndex.zero 1) =ᵐ[volume] P :=
    positiveHalfSpaceModeSobolev_zeroth_ae n
  have hf : pekarUnitLinearizedSource h =ᵐ[volume] F := by
    filter_upwards [pekarUnitLinearizedSource_ae h, hu] with y hs hp
    rw [hs, hp]
  have he := classicalLaplacian_eq_of_weak 1
    (h.val (SobolevMultiIndex.zero 1)) (pekarUnitLinearizedSource h)
    P F (positiveHalfSpaceModeRepresentative_contDiff n) hF hu hf
    (positiveHalfSpaceMode_normal_weak_equation n) x
  simpa only [Complex.ofReal_one, one_mul] using he

end Spatial.Analysis
