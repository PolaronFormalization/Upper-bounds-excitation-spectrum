import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundCompactNonnegative

/-! Nonnegativity of the actual half-space form on the fixed-real part of
the original H¹₀ closure, by its continuous odd extension and genuine core. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

private theorem realCompact_projection_eq
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n)
    (hφ : ∀ x, (φ.val.val x).im = 0) :
    positiveHalfSpaceRealCompactTest n φ = φ := by
  apply Subtype.ext
  ext x
  rw [positiveHalfSpaceRealCompactTest_apply]
  apply Complex.ext <;> simp [hφ x]

def positiveHalfSpaceGround_realCorePoint
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n)
    (hφ : ∀ x, (φ.val.val x).im = 0) :
    HalfSpaceRealZeroBoundarySpace n :=
  ⟨⟨halfSpaceSobolevRestriction n (compactTestToSobolev 1 φ.val),
      halfSpaceCompactTest_mem_zeroBoundaryGraph n φ⟩, by
    change halfSpaceRealProjection n
      (halfSpaceSobolevRestriction n (compactTestToSobolev 1 φ.val)) = _
    rw [halfSpaceRealProjection_compactCore,
      realCompact_projection_eq n φ hφ]⟩

theorem positiveHalfSpaceGround_realOddExtension_core
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n)
    (hφ : ∀ x, (φ.val.val x).im = 0) :
    positiveHalfSpaceGround_realOddExtension n hn
      (positiveHalfSpaceGround_realCorePoint n φ hφ) =
        positiveHalfSpaceOddRealSobolev n φ := by
  let g : ↥(oddSobolevGraph n) :=
    ⟨SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ),
      (mem_oddSobolevGraph_iff n _).mpr
        (positiveHalfSpaceOddRealSobolev_odd n φ)⟩
  have hres : oddSobolevRestriction n hn g =
      (positiveHalfSpaceGround_realCorePoint n φ hφ).val := by
    apply Subtype.ext
    change halfSpaceSobolevRestriction n
      (SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ)) =
        halfSpaceSobolevRestriction n (compactTestToSobolev 1 φ.val)
    rw [positiveHalfSpaceOddRealSobolev_restrict n hn φ,
      realCompact_projection_eq n φ hφ]
  have heq : (oddHalfSpaceEquiv n hn).symm
      (positiveHalfSpaceGround_realCorePoint n φ hφ).val = g := by
    apply (oddHalfSpaceEquiv n hn).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hres.symm
  apply Subtype.ext
  exact congrArg (fun w : ↥(oddSobolevGraph n) => w.val.val) heq

theorem positiveHalfSpaceGround_realForm_nonneg
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n) :
    0 ≤ positiveHalfSpaceGround_realForm n hn v := by
  obtain ⟨φ, hreal, hφ⟩ := exists_halfSpaceRealCore_approximation n v
  let vk : ℕ → HalfSpaceRealZeroBoundarySpace n := fun k =>
    positiveHalfSpaceGround_realCorePoint n (φ k) (hreal k)
  have hvk : Tendsto vk atTop (𝓝 v) :=
    tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr hφ)
  have hlim := (continuous_positiveHalfSpaceGround_realForm n hn).tendsto v |>.comp hvk
  apply isClosed_Ici.mem_of_tendsto hlim
  apply Eventually.of_forall
  intro k
  change 0 ≤ positiveHalfSpaceGround_realForm n hn (vk k)
  rw [positiveHalfSpaceGround_realForm,
    positiveHalfSpaceGround_realOddExtension_core n hn (φ k) (hreal k)]
  exact mul_nonneg (by norm_num) (positiveHalfSpaceGround_compact_realForm_nonneg n hn (φ k))

end Spatial.Analysis
