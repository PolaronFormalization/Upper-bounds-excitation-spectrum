import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundInside
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfFormCoordinates
import ExcitationUpperBound.Analysis.HalfSpaceL2Norm

/-! Restricted L² coordinates of the compact odd real core are the literal
half-space mass and directional-gradient integrals. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

private lemma halfSpaceL2_real_norm_sq
    (n : Spatial.EuclideanSpace3) (u : Spatial.OnePhonon)
    (f : Spatial.EuclideanSpace3 → ℝ)
    (hu : u =ᵐ[volume] (fun x => (f x : ℂ))) :
    ‖halfSpaceL2Restriction n u‖ ^ 2 =
      ∫ x in positiveNormalHalfSpace n, f x ^ 2 := by
  rw [halfSpaceL2Restriction_norm_sq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := positiveNormalHalfSpace n) hu] with x hx
  rw [hx]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem positiveHalfSpaceOddRealSobolev_halfSpace_norm_integrals
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n) :
    let g := SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ)
    ‖halfSpaceL2Restriction n (g.val (SobolevMultiIndex.zero 1))‖ ^ 2 =
      (∫ x in positiveNormalHalfSpace n,
        positiveHalfSpaceOddRealCore n φ x ^ 2) ∧
    (∀ j : Fin 3,
      ‖halfSpaceL2Restriction n (g.val (sobolevFirstIndex j))‖ ^ 2 =
        ∫ x in positiveNormalHalfSpace n,
          (fderiv ℝ (positiveHalfSpaceOddRealCore n φ) x (momentumAxis j)) ^ 2) := by
  dsimp only
  constructor
  · exact halfSpaceL2_real_norm_sq n _ _
      (positiveHalfSpaceOddRealSobolev_zeroth_ae n φ)
  · intro j
    exact halfSpaceL2_real_norm_sq n _ _
      (positiveHalfSpaceOddRealSobolev_first_ae n φ j)

end Spatial.Analysis
