import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundNonnegative
import ExcitationUpperBound.Analysis.MeasureLimits

/-! A zero-form real H¹₀ vector admits genuine real compact approximants
whose zeroth coordinates converge almost everywhere and whose exact
ground-state energies tend to zero. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

theorem positiveHalfSpaceGround_equality_core_sequence
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n)
    (hv : positiveHalfSpaceGround_realForm n hn v = 0) :
    ∃ (φ : ℕ → HalfSpaceCompactTest n) (σ : ℕ → ℕ),
      (∀ k x, ((φ k).val.val x).im = 0) ∧ StrictMono σ ∧
      (∀ᵐ x ∂((volume : Measure Spatial.EuclideanSpace3).restrict
        (positiveNormalHalfSpace n)),
        Tendsto (fun k => (halfSpaceSobolevRestriction n
          (compactTestToSobolev 1 (φ (σ k)).val))
            (SobolevMultiIndex.zero 1) x) atTop
          (𝓝 (v.val.val (SobolevMultiIndex.zero 1) x))) ∧
      Tendsto (fun k => unitLinearizedRealForm
        (positiveHalfSpaceOddRealSobolev n (φ (σ k)))
        (positiveHalfSpaceOddRealSobolev n (φ (σ k)))) atTop (𝓝 0) := by
  obtain ⟨φ, hreal, hφ⟩ := exists_halfSpaceRealCore_approximation n v
  let vk : ℕ → HalfSpaceRealZeroBoundarySpace n := fun k =>
    positiveHalfSpaceGround_realCorePoint n (φ k) (hreal k)
  have hvk : Tendsto vk atTop (𝓝 v) :=
    tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr hφ)
  have henergy : Tendsto (fun k => unitLinearizedRealForm
        (positiveHalfSpaceOddRealSobolev n (φ k))
        (positiveHalfSpaceOddRealSobolev n (φ k))) atTop (𝓝 0) := by
    have ht := (continuous_positiveHalfSpaceGround_realForm n hn).tendsto v |>.comp hvk
    have hm : Tendsto (fun k => 2 * positiveHalfSpaceGround_realForm n hn (vk k))
        atTop (𝓝 (2 * positiveHalfSpaceGround_realForm n hn v)) :=
      (continuous_const.mul continuous_id).tendsto _ |>.comp ht
    rw [hv, mul_zero] at hm
    convert hm using 1
    funext k
    rw [positiveHalfSpaceGround_realForm,
      positiveHalfSpaceGround_realOddExtension_core n hn (φ k) (hreal k)]
    ring
  have hzero : Tendsto (fun k =>
      (halfSpaceSobolevRestriction n (compactTestToSobolev 1 (φ k).val))
        (SobolevMultiIndex.zero 1)) atTop
      (𝓝 (v.val.val (SobolevMultiIndex.zero 1))) := by
    exact ((PiLp.proj (𝕜 := ℝ) 2
      (fun _ : SobolevMultiIndex 1 =>
        Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).restrict
          (positiveNormalHalfSpace n)))
      (SobolevMultiIndex.zero 1)).continuous.tendsto v.val.val).comp hφ
  obtain ⟨σ, hσ, hpoint⟩ := exists_strictMono_tendsto_ae_of_tendsto_L2 hzero
  exact ⟨φ, σ, hreal, hσ, hpoint, henergy.comp hσ.tendsto_atTop⟩

end Spatial.Analysis
