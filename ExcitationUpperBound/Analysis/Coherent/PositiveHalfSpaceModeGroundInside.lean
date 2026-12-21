import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundProduct
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfFormOddCore

/-! On the open positive half-space, the actual compact odd extension is
the original real compact trial, including its ordinary first derivatives. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology
namespace Spatial.Analysis

lemma positiveHalfSpaceOddRealCore_eq_inside
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) {x : Spatial.EuclideanSpace3}
    (hx : x ∈ positiveNormalHalfSpace n) :
    positiveHalfSpaceOddRealCore n φ x = (φ.val.val x).re := by
  have hc := halfSpaceReflection_normalCoordinate n hn 0 x
  simp only [halfSpaceReflection_apply, zero_smul, sub_zero, add_zero,
    mul_zero, zero_sub] at hc
  have hnot : normalReflection n x ∉ positiveNormalHalfSpace n := by
    change ¬ 0 < ⟪n, normalReflection n x⟫_ℝ
    change 0 < ⟪n, x⟫_ℝ at hx
    rw [hc]
    linarith
  have hz : φ.val.val (normalReflection n x) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => hnot (φ.property hs))
  unfold positiveHalfSpaceOddRealCore compactHalfSpaceOddExtension
  simp only [CompactSchwartzTest.add_apply, CompactSchwartzTest.smul_apply,
    CompactSchwartzTest.compOrthogonal_apply, hz, mul_zero, add_zero]

lemma positiveHalfSpaceOddRealCore_directional_eq_inside
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) (j : Fin 3) {x : Spatial.EuclideanSpace3}
    (hx : x ∈ positiveNormalHalfSpace n) :
    fderiv ℝ (positiveHalfSpaceOddRealCore n φ) x (momentumAxis j) =
      fderiv ℝ (fun y => (φ.val.val y).re) x (momentumAxis j) := by
  have he : positiveHalfSpaceOddRealCore n φ =ᶠ[𝓝 x]
      (fun y => (φ.val.val y).re) := by
    filter_upwards [(isOpen_affinePositiveHalfSpace n 0).mem_nhds hx] with y hy
    exact positiveHalfSpaceOddRealCore_eq_inside n hn φ hy
  exact congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℝ => L (momentumAxis j))
    he.fderiv_eq

end Spatial.Analysis
