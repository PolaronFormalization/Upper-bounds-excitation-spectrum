import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceMode

/-! The genuine compact smooth interior test f²/p. The quotient is defined
only on the open half-space where p is positive and is zero near its boundary. -/
noncomputable section
open Classical MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology
namespace Spatial.Analysis

def positiveHalfSpaceGroundSquareFunction (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) (x : Spatial.EuclideanSpace3) : ℝ :=
  if x ∈ positiveNormalHalfSpace n then
    (φ.val.val x).re ^ 2 / (positiveHalfSpaceModeRepresentative n x).re
  else 0

private lemma positiveHalfSpaceGroundSquareFunction_zero_near
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n)
    {x : Spatial.EuclideanSpace3} (hx : x ∉ tsupport φ.val.val) :
    positiveHalfSpaceGroundSquareFunction n φ =ᶠ[𝓝 x] fun _ => 0 := by
  have hφ := notMem_tsupport_iff_eventuallyEq.mp hx
  filter_upwards [hφ] with y hy
  unfold positiveHalfSpaceGroundSquareFunction
  by_cases hhy : y ∈ positiveNormalHalfSpace n
  · rw [if_pos hhy, hy]
    simp
  · rw [if_neg hhy]

lemma positiveHalfSpaceGroundSquareFunction_smooth
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n) :
    ContDiff ℝ ∞ (positiveHalfSpaceGroundSquareFunction n φ) := by
  let f : Spatial.EuclideanSpace3 → ℝ := fun x => (φ.val.val x).re
  let p : Spatial.EuclideanSpace3 → ℝ := fun x =>
    (positiveHalfSpaceModeRepresentative n x).re
  have hf : ContDiff ℝ ∞ f :=
    Complex.reCLM.contDiff.comp (φ.val.val.smooth (⊤ : ℕ∞))
  have hp : ContDiff ℝ ∞ p :=
    Complex.reCLM.contDiff.comp (positiveHalfSpaceModeRepresentative_contDiff n)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ positiveNormalHalfSpace n
  · have hne : p x ≠ 0 := (positiveHalfSpaceModeRepresentative_pos n hx).ne'
    have hdiv : ContDiffAt ℝ ∞ (fun y => f y ^ 2 / p y) x :=
      (hf.contDiffAt.pow 2).div hp.contDiffAt hne
    apply hdiv.congr_of_eventuallyEq
    filter_upwards [(isOpen_affinePositiveHalfSpace n 0).mem_nhds hx] with y hy
    simp only [positiveHalfSpaceGroundSquareFunction, if_pos hy, f, p]
  · have hnot : x ∉ tsupport φ.val.val := fun hs => hx (φ.property hs)
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Spatial.EuclideanSpace3 => (0 : ℝ)) x)
      |>.congr_of_eventuallyEq
        (positiveHalfSpaceGroundSquareFunction_zero_near n φ hnot)

lemma positiveHalfSpaceGroundSquareFunction_compact
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n) :
    HasCompactSupport (positiveHalfSpaceGroundSquareFunction n φ) := by
  have hs : tsupport (positiveHalfSpaceGroundSquareFunction n φ) ⊆
      tsupport φ.val.val := by
    intro x hx
    by_contra hnot
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (positiveHalfSpaceGroundSquareFunction_zero_near n φ hnot)) hx
  exact φ.val.property.of_isClosed_subset (isClosed_tsupport _) hs

def positiveHalfSpaceGroundSquareTest (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) : HalfSpaceCompactTest n :=
  ⟨CompactSchwartzTest.ofRealFunction
      (positiveHalfSpaceGroundSquareFunction n φ)
      (positiveHalfSpaceGroundSquareFunction_smooth n φ)
      (positiveHalfSpaceGroundSquareFunction_compact n φ), by
    rw [CompactSchwartzTest.tsupport_ofRealFunction]
    exact (show tsupport (positiveHalfSpaceGroundSquareFunction n φ) ⊆
      tsupport φ.val.val from by
        intro x hx
        by_contra hnot
        exact (notMem_tsupport_iff_eventuallyEq.mpr
          (positiveHalfSpaceGroundSquareFunction_zero_near n φ hnot)) hx).trans φ.property⟩

end Spatial.Analysis
