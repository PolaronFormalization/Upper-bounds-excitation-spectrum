import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundQuotientTest
import ExcitationUpperBound.Pekar.CompactGroundStateTransform

/-! The actual compact smooth quotient z=f/p supported strictly inside H.
It is the test used in the existing pointwise ground-state derivative algebra. -/
noncomputable section
open Classical MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology
namespace Spatial.Analysis

def positiveHalfSpaceGroundRatioFunction (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) (x : Spatial.EuclideanSpace3) : ℝ :=
  if x ∈ positiveNormalHalfSpace n then
    (φ.val.val x).re / (positiveHalfSpaceModeRepresentative n x).re
  else 0

private lemma positiveHalfSpaceGroundRatioFunction_zero_near
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n)
    {x : Spatial.EuclideanSpace3} (hx : x ∉ tsupport φ.val.val) :
    positiveHalfSpaceGroundRatioFunction n φ =ᶠ[𝓝 x] fun _ => 0 := by
  have hφ := notMem_tsupport_iff_eventuallyEq.mp hx
  filter_upwards [hφ] with y hy
  unfold positiveHalfSpaceGroundRatioFunction
  by_cases hhy : y ∈ positiveNormalHalfSpace n
  · rw [if_pos hhy, hy]
    simp
  · rw [if_neg hhy]

lemma positiveHalfSpaceGroundRatioFunction_smooth
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n) :
    ContDiff ℝ ∞ (positiveHalfSpaceGroundRatioFunction n φ) := by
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
    have hdiv : ContDiffAt ℝ ∞ (fun y => f y / p y) x :=
      hf.contDiffAt.div hp.contDiffAt hne
    apply hdiv.congr_of_eventuallyEq
    filter_upwards [(isOpen_affinePositiveHalfSpace n 0).mem_nhds hx] with y hy
    simp only [positiveHalfSpaceGroundRatioFunction, if_pos hy, f, p]
  · have hnot : x ∉ tsupport φ.val.val := fun hs => hx (φ.property hs)
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Spatial.EuclideanSpace3 => (0 : ℝ)) x)
      |>.congr_of_eventuallyEq
        (positiveHalfSpaceGroundRatioFunction_zero_near n φ hnot)

lemma positiveHalfSpaceGroundRatioFunction_compact
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n) :
    HasCompactSupport (positiveHalfSpaceGroundRatioFunction n φ) := by
  have hs : tsupport (positiveHalfSpaceGroundRatioFunction n φ) ⊆
      tsupport φ.val.val := by
    intro x hx
    by_contra hnot
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (positiveHalfSpaceGroundRatioFunction_zero_near n φ hnot)) hx
  exact φ.val.property.of_isClosed_subset (isClosed_tsupport _) hs

def positiveHalfSpaceGroundRatioTest (n : Spatial.EuclideanSpace3)
    (φ : HalfSpaceCompactTest n) : HalfSpaceCompactTest n :=
  ⟨CompactSchwartzTest.ofRealFunction
      (positiveHalfSpaceGroundRatioFunction n φ)
      (positiveHalfSpaceGroundRatioFunction_smooth n φ)
      (positiveHalfSpaceGroundRatioFunction_compact n φ), by
    rw [CompactSchwartzTest.tsupport_ofRealFunction]
    exact (show tsupport (positiveHalfSpaceGroundRatioFunction n φ) ⊆
      tsupport φ.val.val from by
        intro x hx
        by_contra hnot
        exact (notMem_tsupport_iff_eventuallyEq.mpr
          (positiveHalfSpaceGroundRatioFunction_zero_near n φ hnot)) hx).trans φ.property⟩

@[simp] lemma positiveHalfSpaceGroundRatioTest_apply
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n)
    (x : Spatial.EuclideanSpace3) :
    (positiveHalfSpaceGroundRatioTest n φ).val.val x =
      (positiveHalfSpaceGroundRatioFunction n φ x : ℂ) := rfl

end Spatial.Analysis
