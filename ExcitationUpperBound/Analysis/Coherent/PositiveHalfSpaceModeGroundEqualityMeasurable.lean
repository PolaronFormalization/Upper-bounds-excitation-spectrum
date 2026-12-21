import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundEqualityCompactBound

/-! The limiting restricted L² value has a measurable representative;
the exact compact subsequence converges to that representative almost
everywhere in the actual half-space measure. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_equality_measurable_limit
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n)
    (hv : positiveHalfSpaceGround_realForm n hn v = 0) :
    ∃ (φ : ℕ → HalfSpaceCompactTest n) (σ : ℕ → ℕ)
      (F : Spatial.EuclideanSpace3 → ℂ),
      (∀ k x, ((φ k).val.val x).im = 0) ∧ StrictMono σ ∧
      Measurable F ∧
      (F =ᵐ[((volume : Measure Spatial.EuclideanSpace3).restrict
        (positiveNormalHalfSpace n))]
        v.val.val (SobolevMultiIndex.zero 1)) ∧
      (∀ᵐ x ∂((volume : Measure Spatial.EuclideanSpace3).restrict
        (positiveNormalHalfSpace n)),
        Tendsto (fun k => (φ (σ k)).val.val x) atTop (𝓝 (F x))) ∧
      Tendsto (fun k => unitLinearizedRealForm
        (positiveHalfSpaceOddRealSobolev n (φ (σ k)))
        (positiveHalfSpaceOddRealSobolev n (φ (σ k)))) atTop (𝓝 0) := by
  obtain ⟨φ, σ, hreal, hσ, hpoint, henergy⟩ :=
    positiveHalfSpaceGround_equality_literal_sequence n hn v hv
  let μ : Measure Spatial.EuclideanSpace3 :=
    (volume : Measure Spatial.EuclideanSpace3).restrict (positiveNormalHalfSpace n)
  let u : Spatial.EuclideanSpace3 → ℂ :=
    v.val.val (SobolevMultiIndex.zero 1)
  have hu : AEMeasurable u μ :=
    (Lp.aestronglyMeasurable (v.val.val (SobolevMultiIndex.zero 1))).aemeasurable
  let F := hu.mk u
  refine ⟨φ, σ, F, hreal, hσ, hu.measurable_mk, hu.ae_eq_mk.symm, ?_, henergy⟩
  filter_upwards [hpoint, hu.ae_eq_mk] with x hx he
  change Tendsto (fun k => (φ (σ k)).val.val x) atTop (𝓝 (u x)) at hx
  change Tendsto (fun k => (φ (σ k)).val.val x) atTop (𝓝 (F x))
  have he' : u x = F x := he
  rw [← he']
  exact hx

end Spatial.Analysis
