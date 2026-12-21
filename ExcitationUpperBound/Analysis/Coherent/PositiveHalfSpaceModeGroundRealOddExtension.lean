import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundRealOddCore
import ExcitationUpperBound.Analysis.Radial.OddHalfSpaceExtension

/-! The bounded inverse of actual odd restriction preserves the original
fixed-real Sobolev graph on the real H¹₀ closure. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

private theorem realCompactTest_projection_eq
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n)
    (hφ : ∀ x, (φ.val.val x).im = 0) :
    positiveHalfSpaceRealCompactTest n φ = φ := by
  apply Subtype.ext
  ext x
  rw [positiveHalfSpaceRealCompactTest_apply]
  apply Complex.ext
  · simp
  · simp [hφ x]

theorem positiveHalfSpaceGround_oddInverse_real
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n) :
    (((oddHalfSpaceEquiv n hn).symm v.val).val).val ∈
      sobolevRealWeakGraph 1 := by
  obtain ⟨φ, hreal, hφ⟩ := exists_halfSpaceRealCore_approximation n v
  let vk : ℕ → HalfSpaceZeroBoundarySpace n := fun k =>
    ⟨halfSpaceSobolevRestriction n (compactTestToSobolev 1 (φ k).val),
      halfSpaceCompactTest_mem_zeroBoundaryGraph n (φ k)⟩
  have hvk : Tendsto vk atTop (𝓝 v.val) :=
    tendsto_subtype_rng.mpr hφ
  let gk : ℕ → ↥(oddSobolevGraph n) := fun k =>
    ⟨SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n (φ k)),
      (mem_oddSobolevGraph_iff n _).mpr
        (positiveHalfSpaceOddRealSobolev_odd n (φ k))⟩
  have hrestrict (k : ℕ) : oddSobolevRestriction n hn (gk k) = vk k := by
    apply Subtype.ext
    change halfSpaceSobolevRestriction n
      (SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n (φ k))) =
      halfSpaceSobolevRestriction n (compactTestToSobolev 1 (φ k).val)
    rw [positiveHalfSpaceOddRealSobolev_restrict n hn (φ k),
      realCompactTest_projection_eq n (φ k) (hreal k)]
  have hgk : Tendsto gk atTop
      (𝓝 ((oddHalfSpaceEquiv n hn).symm v.val)) := by
    have ht := ((oddHalfSpaceEquiv n hn).symm.continuous.tendsto v.val).comp hvk
    convert ht using 1
    funext k
    apply (oddHalfSpaceEquiv n hn).injective
    dsimp only [Function.comp_apply]
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hrestrict k
  have hraw : Tendsto (fun k => (gk k).val.val) atTop
      (𝓝 (((oddHalfSpaceEquiv n hn).symm v.val).val).val) := by
    exact ((continuous_subtype_val.comp continuous_subtype_val).tendsto _).comp hgk
  apply (isClosed_sobolevRealWeakGraph 1).mem_of_tendsto hraw
  apply Eventually.of_forall
  intro k
  exact (positiveHalfSpaceOddRealSobolev n (φ k)).property

end Spatial.Analysis
