import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundCompactIdentity
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundPairIdentity
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundNormIntegrals
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfFormExact

/-! The exact compact-test ground-state identity for the literal reflected
half-space quadratic form. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

private theorem positiveHalfSpaceGround_mass_potential_split
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n) :
    (∫ x in positiveNormalHalfSpace n,
      (1 - (pekarUnitChoquardPotential x).re) * (φ.val.val x).re ^ 2) =
      (∫ x in positiveNormalHalfSpace n, (φ.val.val x).re ^ 2) -
      (∫ x in positiveNormalHalfSpace n,
        (pekarUnitChoquardPotential x).re * (φ.val.val x).re ^ 2) := by
  let f : Spatial.EuclideanSpace3 → ℝ := fun x => (φ.val.val x).re
  have hf : Continuous f := Complex.continuous_re.comp φ.val.val.continuous
  have hfs : HasCompactSupport f :=
    φ.val.property.comp_left (g := Complex.re) (by simp)
  have hV : Continuous (fun x => (pekarUnitChoquardPotential x).re) :=
    Complex.continuous_re.comp pekarUnitChoquardPotential_continuous
  have hmass : Integrable (fun x => f x ^ 2) volume := by
    have hi : Integrable (fun x => f x * f x) volume :=
      (hf.mul hf).integrable_of_hasCompactSupport hfs.mul_right
    simpa only [pow_two] using hi
  have hpot : Integrable (fun x => (pekarUnitChoquardPotential x).re * f x ^ 2)
      volume := by
    have hi : Integrable (fun x => (pekarUnitChoquardPotential x).re *
        (f x * f x)) volume :=
      (hV.mul (hf.mul hf)).integrable_of_hasCompactSupport
        (hfs.mul_right).mul_left
    simpa only [pow_two] using hi
  change (∫ x in positiveNormalHalfSpace n,
    (1 - (pekarUnitChoquardPotential x).re) * f x ^ 2) = _
  calc
    _ = ∫ x in positiveNormalHalfSpace n,
          f x ^ 2 - (pekarUnitChoquardPotential x).re * f x ^ 2 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by ring)
    _ = _ := integral_sub hmass.integrableOn hpot.integrableOn

private theorem positiveHalfSpaceGround_source_nested
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n) :
    (∫ x in positiveNormalHalfSpace n,
      positiveHalfSpaceGroundSquareFunction n φ x *
        (∫ y in positiveNormalHalfSpace n,
          positiveHalfSpaceModeKernel n x y *
            (positiveHalfSpaceModeRepresentative n y).re)) =
      ∫ x in positiveNormalHalfSpace n,
        ∫ y in positiveNormalHalfSpace n,
          positiveHalfSpaceModeKernel n x y *
            positiveHalfSpaceGroundSquareFunction n φ x *
              (positiveHalfSpaceModeRepresentative n y).re := by
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
  intro x hx
  dsimp only
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
  intro y hy
  ring

theorem positiveHalfSpaceGround_compact_integral_identity
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    (∫ x in positiveNormalHalfSpace n, (φ.val.val x).re ^ 2) +
      (∑ j : Fin 3, ∫ x in positiveNormalHalfSpace n,
        (fderiv ℝ (fun y => (φ.val.val y).re) x (momentumAxis j)) ^ 2) -
      (∫ x in positiveNormalHalfSpace n,
        (pekarUnitChoquardPotential x).re * (φ.val.val x).re ^ 2) -
      (∫ x in positiveNormalHalfSpace n,
        ∫ y in positiveNormalHalfSpace n,
          positiveHalfSpaceModeKernel n x y *
            (φ.val.val x).re * (φ.val.val y).re) =
      (∑ j : Fin 3, ∫ x in positiveNormalHalfSpace n,
        ((positiveHalfSpaceModeRepresentative n x).re) ^ 2 *
          (fderiv ℝ (positiveHalfSpaceGroundRatioFunction n φ) x
            (momentumAxis j)) ^ 2) +
      (1 / 2 : ℝ) *
        ∫ x in positiveNormalHalfSpace n,
          ∫ y in positiveNormalHalfSpace n,
            positiveHalfSpaceModeKernel n x y *
              (positiveHalfSpaceModeRepresentative n x).re *
              (positiveHalfSpaceModeRepresentative n y).re *
              (positiveHalfSpaceGroundRatioFunction n φ x -
                positiveHalfSpaceGroundRatioFunction n φ y) ^ 2 := by
  have hl := positiveHalfSpaceGround_compact_local_identity n hn φ
  have hp := positiveHalfSpaceGround_compact_pair_identity n hn φ
  rw [positiveHalfSpaceGround_mass_potential_split n φ,
    positiveHalfSpaceGround_source_nested n φ] at hl
  linarith

end Spatial.Analysis
