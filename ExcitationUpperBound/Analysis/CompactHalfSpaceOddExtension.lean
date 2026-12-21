import ExcitationUpperBound.Analysis.HalfSpaceSobolevDomain
import ExcitationUpperBound.Analysis.Radial.OddSobolevCore

/-! Actual compact odd extension of an interior half-space test. All original
weak coordinates, including the three derivatives, restrict to the given core. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace Spatial.Analysis

def compactHalfSpaceOddExtension (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) : CompactSchwartzTest :=
  CompactSchwartzTest.add φ.val (CompactSchwartzTest.smul (-1)
    (CompactSchwartzTest.compOrthogonal φ.val (normalReflection n)))

lemma compactHalfSpaceOddExtension_odd (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) (x : Spatial.EuclideanSpace3) :
    (compactHalfSpaceOddExtension n φ).val (normalReflection n x) =
      -(compactHalfSpaceOddExtension n φ).val x := by
  have hs : normalReflection n (normalReflection n x) = x :=
    Submodule.reflection_reflection _ x
  change φ.val.val (normalReflection n x) + (-1 : ℂ) *
      φ.val.val (normalReflection n (normalReflection n x)) =
    -(φ.val.val x + (-1 : ℂ) * φ.val.val (normalReflection n x))
  rw [hs]
  ring

private lemma reflected_halfSpaceTest_notMem_tsupport
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (φ : HalfSpaceCompactTest n)
    (x : Spatial.EuclideanSpace3) (hx : x ∈ positiveNormalHalfSpace n) :
    x ∉ tsupport (CompactSchwartzTest.compOrthogonal φ.val (normalReflection n)).val := by
  intro hs
  have he : tsupport (CompactSchwartzTest.compOrthogonal φ.val (normalReflection n)).val =
      (normalReflection n) ⁻¹' tsupport φ.val.val := by
    change tsupport (φ.val.val ∘ normalReflection n) = _
    exact tsupport_comp_eq_preimage φ.val.val (normalReflection n).toHomeomorph
  rw [he] at hs
  have hp := φ.property hs
  have hc := halfSpaceReflection_normalCoordinate n hn 0 x
  simp only [halfSpaceReflection_apply, zero_smul, sub_zero, add_zero, mul_zero, zero_sub] at hc
  change 0 < ⟪n, x⟫_ℝ at hx
  change 0 < ⟪n, normalReflection n x⟫_ℝ at hp
  rw [hc] at hp
  linarith

/-- Every original derivative coordinate of the reflected interior test
vanishes on the positive half-space, by actual derivative support containment. -/
lemma halfSpaceSobolevRestriction_reflected_compactTest_eq_zero
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (φ : HalfSpaceCompactTest n) :
    halfSpaceSobolevRestriction n (compactTestToSobolev 1
      (CompactSchwartzTest.compOrthogonal φ.val (normalReflection n))) = 0 := by
  let ψ := CompactSchwartzTest.compOrthogonal φ.val (normalReflection n)
  ext β : 1
  change LpToLpRestrictCLM Spatial.EuclideanSpace3 ℂ ℂ volume 2
      (positiveNormalHalfSpace n) ((compactTestToSobolev 1 ψ).val β) = 0
  apply Lp.ext
  have hrep : CompactSchwartzTest.toLp 2 (sobolevTestDerivative β ψ)
      =ᵐ[(volume : Measure Spatial.EuclideanSpace3).restrict (positiveNormalHalfSpace n)]
        (sobolevTestDerivative β ψ).val :=
    ae_restrict_of_ae (CompactSchwartzTest.toLp_ae 2 (sobolevTestDerivative β ψ))
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ (positiveNormalHalfSpace n)
      ((compactTestToSobolev 1 ψ).val β), hrep,
    ae_restrict_mem (isOpen_affinePositiveHalfSpace n 0).measurableSet,
    Lp.coeFn_zero ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).restrict
      (positiveNormalHalfSpace n))] with x hr hd hx hz
  change (compactTestToSobolev 1 ψ).val β x = (sobolevTestDerivative β ψ).val x at hd
  rw [hr, hd, hz]
  apply image_eq_zero_of_notMem_tsupport
  intro hder
  have hs : x ∈ tsupport ψ.val :=
    CompactSchwartzTest.tsupport_iteratedCoordinateDerivative_subset β.word.get ψ hder
  exact reflected_halfSpaceTest_notMem_tsupport n hn φ x hx hs

/-- The actual odd extension restricts to every coordinate of the original
interior test, rather than merely agreeing in its zeroth coordinate. -/
theorem halfSpaceSobolevRestriction_compactHalfSpaceOddExtension
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (φ : HalfSpaceCompactTest n) :
    halfSpaceSobolevRestriction n (compactTestToSobolev 1 (compactHalfSpaceOddExtension n φ)) =
      halfSpaceSobolevRestriction n (compactTestToSobolev 1 φ.val) := by
  unfold compactHalfSpaceOddExtension
  rw [compactTestToSobolev_add, compactTestToSobolev_smul, map_add, map_smul,
    halfSpaceSobolevRestriction_reflected_compactTest_eq_zero n hn φ, smul_zero, add_zero]

end Spatial.Analysis
