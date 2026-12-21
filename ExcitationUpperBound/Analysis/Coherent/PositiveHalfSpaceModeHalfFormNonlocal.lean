import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfFormOddCore

/-! The nonlocal part of the actual compact odd core's full-space form is
the literal positive reflected-kernel double integral on H. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

theorem positiveHalfSpaceOddCore_coulomb_pairing_eq_kernel
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    (∫ x, positiveHalfSpaceOddCoreDensity n φ x *
      ∫ y, ‖x - y‖⁻¹ * positiveHalfSpaceOddCoreDensity n φ y) =
      ∫ x in positiveNormalHalfSpace n,
        ∫ y in positiveNormalHalfSpace n,
          positiveHalfSpaceModeKernel n x y *
            positiveHalfSpaceOddRealCore n φ x *
            positiveHalfSpaceOddRealCore n φ y := by
  rw [real_coulombPairing_eq_odd_halfSpace n hn
    (positiveHalfSpaceOddCoreDensity_memLp_one n φ)
    (positiveHalfSpaceOddCoreDensity_memLp_three n φ)
    (positiveHalfSpaceOddCoreDensity_odd n hn φ)]
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
  intro x _
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
  intro y _
  unfold positiveHalfSpaceOddCoreDensity positiveHalfSpaceModeKernel
  dsimp only
  rw [pekarUnitChoquardRepresentative_radial_profile,
    pekarUnitChoquardRepresentative_radial_profile]
  simp only [Complex.ofReal_re]
  ring

end Spatial.Analysis
