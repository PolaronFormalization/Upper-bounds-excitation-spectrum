import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeCoulombPotential
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeClassical

/-! The literal positive mode solves the reflected-kernel L₊ equation at every
point of the open half-space (indeed at every point of the ambient space). -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

private lemma positiveHalfSpaceMode_kernel_integral
    (n : Spatial.EuclideanSpace3) (x : Spatial.EuclideanSpace3) :
    (∫ y in positiveNormalHalfSpace n,
      positiveHalfSpaceModeKernel n x y *
        (positiveHalfSpaceModeRepresentative n y).re) =
      2 * pekarUnitChoquardRadialProfile ‖x‖ *
        ∫ y in positiveNormalHalfSpace n,
          (‖x - y‖⁻¹ - ‖x - normalReflection n y‖⁻¹) *
            positiveHalfSpaceModeRealDensity n y := by
  calc
    (∫ y in positiveNormalHalfSpace n,
      positiveHalfSpaceModeKernel n x y *
        (positiveHalfSpaceModeRepresentative n y).re) =
      ∫ y in positiveNormalHalfSpace n,
        (2 * pekarUnitChoquardRadialProfile ‖x‖) *
          ((‖x - y‖⁻¹ - ‖x - normalReflection n y‖⁻¹) *
            positiveHalfSpaceModeRealDensity n y) := by
        apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
        intro y _
        unfold positiveHalfSpaceModeKernel positiveHalfSpaceModeRealDensity
        dsimp only
        rw [pekarUnitChoquardRepresentative_radial_profile, Complex.ofReal_re]
        ring
    _ = _ := by rw [integral_const_mul]

/-- The exact equation with the literal reflected Coulomb kernel. -/
theorem positiveHalfSpaceMode_halfSpace_equation
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (x : Spatial.EuclideanSpace3) (hx : x ∈ positiveNormalHalfSpace n) :
    -spatialClassicalLaplacian (positiveHalfSpaceModeRepresentative n) x +
        ((1 : ℂ) - pekarUnitChoquardPotential x) *
          positiveHalfSpaceModeRepresentative n x -
        ((∫ y in positiveNormalHalfSpace n,
          positiveHalfSpaceModeKernel n x y *
            (positiveHalfSpaceModeRepresentative n y).re : ℝ) : ℂ) = 0 := by
  have he := positiveHalfSpaceMode_classical_equation n x
  rw [positiveHalfSpaceMode_coulomb_halfSpace n hn x,
    pekarUnitChoquardRepresentative_radial_profile] at he
  have hK := positiveHalfSpaceMode_kernel_integral n x
  have hKC := congrArg (fun t : ℝ => (t : ℂ)) hK
  push_cast at hKC
  linear_combination he - hKC

end Spatial.Analysis
