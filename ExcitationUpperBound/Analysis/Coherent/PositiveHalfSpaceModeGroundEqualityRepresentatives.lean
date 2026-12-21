import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundEqualitySequence

/-! The AE subsequence is expressed in the literal smooth representatives,
with the restricted L² evaluation identities intersected over all indices. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_equality_literal_sequence
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n)
    (hv : positiveHalfSpaceGround_realForm n hn v = 0) :
    ∃ (φ : ℕ → HalfSpaceCompactTest n) (σ : ℕ → ℕ),
      (∀ k x, ((φ k).val.val x).im = 0) ∧ StrictMono σ ∧
      (∀ᵐ x ∂((volume : Measure Spatial.EuclideanSpace3).restrict
        (positiveNormalHalfSpace n)),
        Tendsto (fun k => (φ (σ k)).val.val x) atTop
          (𝓝 (v.val.val (SobolevMultiIndex.zero 1) x))) ∧
      Tendsto (fun k => unitLinearizedRealForm
        (positiveHalfSpaceOddRealSobolev n (φ (σ k)))
        (positiveHalfSpaceOddRealSobolev n (φ (σ k)))) atTop (𝓝 0) := by
  obtain ⟨φ, σ, hreal, hσ, hpoint, henergy⟩ :=
    positiveHalfSpaceGround_equality_core_sequence n hn v hv
  let μ : Measure Spatial.EuclideanSpace3 :=
    (volume : Measure Spatial.EuclideanSpace3).restrict (positiveNormalHalfSpace n)
  have hrep (k : ℕ) :
      (halfSpaceSobolevRestriction n (compactTestToSobolev 1 (φ (σ k)).val))
        (SobolevMultiIndex.zero 1) =ᵐ[μ]
          (φ (σ k)).val.val := by
    change LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2
      (positiveNormalHalfSpace n)
      ((compactTestToSobolev 1 (φ (σ k)).val).val
        (SobolevMultiIndex.zero 1)) =ᵐ[μ] _
    rw [compactTestToSobolev_zeroth]
    exact (LpToLpRestrictCLM_coeFn ℂ (positiveNormalHalfSpace n)
      (CompactSchwartzTest.toLp 2 (φ (σ k)).val)).trans
        (ae_restrict_of_ae (CompactSchwartzTest.toLp_ae 2 (φ (σ k)).val))
  have hall : ∀ᵐ x ∂μ, ∀ k : ℕ,
      (halfSpaceSobolevRestriction n (compactTestToSobolev 1 (φ (σ k)).val))
        (SobolevMultiIndex.zero 1) x = (φ (σ k)).val.val x :=
    ae_all_iff.mpr hrep
  refine ⟨φ, σ, hreal, hσ, ?_, henergy⟩
  filter_upwards [hpoint, hall] with x hx hr
  have heq : (fun k => (φ (σ k)).val.val x) =
      (fun k => (halfSpaceSobolevRestriction n
        (compactTestToSobolev 1 (φ (σ k)).val))
          (SobolevMultiIndex.zero 1) x) := funext fun k => (hr k).symm
  rw [heq]
  exact hx

end Spatial.Analysis
