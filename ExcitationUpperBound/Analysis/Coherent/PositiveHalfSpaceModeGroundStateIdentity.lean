import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundEqualityConstant

/-! The blueprint half-space ground-state identity, positivity on the
actual fixed-real H¹₀ closure, and its almost everywhere equality case. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem positiveHalfSpaceGroundStateIdentity_spec
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) :
    (∀ (φ : HalfSpaceCompactTest n)
      (hφ : ∀ x, (φ.val.val x).im = 0),
      positiveHalfSpaceGround_realForm n hn
        (positiveHalfSpaceGround_realCorePoint n φ hφ) =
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
                  positiveHalfSpaceGroundRatioFunction n φ y) ^ 2) ∧
    (∀ v : HalfSpaceRealZeroBoundarySpace n,
      0 ≤ positiveHalfSpaceGround_realForm n hn v) ∧
    (∀ v : HalfSpaceRealZeroBoundarySpace n,
      positiveHalfSpaceGround_realForm n hn v = 0 →
        ∃ c : ℝ,
          v.val.val (SobolevMultiIndex.zero 1) =ᵐ[
            (volume : Measure Spatial.EuclideanSpace3).restrict
              (positiveNormalHalfSpace n)]
            (fun x => c • positiveHalfSpaceModeRepresentative n x)) := by
  refine ⟨?_, positiveHalfSpaceGround_realForm_nonneg n hn, ?_⟩
  · intro φ hφ
    rw [positiveHalfSpaceGround_realForm,
      positiveHalfSpaceGround_realOddExtension_core n hn φ hφ,
      positiveHalfSpaceGround_compact_realForm_identity n hn φ]
    ring
  · intro v hv
    exact positiveHalfSpaceGround_realForm_eq_zero_iff_mode_ae n hn v hv

end Spatial.Analysis
