import ExcitationUpperBound.Analysis.HalfSpaceSobolevDomain
import ExcitationUpperBound.Analysis.Radial.OddSobolevCore

/-! The represented interior compact core is already linear. Thus its span
in the definition of H¹₀ adds no functions before taking the closure. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace Spatial.Analysis

lemma mem_halfSpaceCompactCore_iff (n : Spatial.EuclideanSpace3)
    (v : HalfSpaceSobolevAmbient n) :
    v ∈ halfSpaceCompactCore n ↔ ∃ φ : HalfSpaceCompactTest n,
      halfSpaceSobolevRestriction n (compactTestToSobolev 1 φ.val) = v := by
  constructor
  · intro hv
    refine Submodule.span_induction (p := fun v _ => ∃ φ : HalfSpaceCompactTest n,
      halfSpaceSobolevRestriction n (compactTestToSobolev 1 φ.val) = v)
      (fun _ hx => hx) ?_ ?_ ?_ hv
    · let φ : CompactSchwartzTest := CompactSchwartzTest.ofFunction (fun _ => 0)
        contDiff_const (by simp [HasCompactSupport])
      have hs : tsupport φ.val ⊆ positiveNormalHalfSpace n := by
        change tsupport (fun _ : Spatial.EuclideanSpace3 => (0 : ℂ)) ⊆ _
        simp
      refine ⟨⟨φ, hs⟩, ?_⟩
      have hz : compactTestToSobolev 1 φ = 0 := by
        apply sobolevWeakSpace_zeroth_injective 1
        change CompactSchwartzTest.toLp 2 (sobolevTestDerivative (SobolevMultiIndex.zero 1) φ) = 0
        rw [sobolevTestDerivative_zero]
        apply Lp.ext
        filter_upwards [CompactSchwartzTest.toLp_ae 2 φ,
          (Lp.coeFn_zero ℂ 2 volume)]
          with x hx hzero
        exact hx.trans hzero.symm
      rw [hz, map_zero]
    · intro x y _ _ hx hy
      obtain ⟨φ, rfl⟩ := hx
      obtain ⟨ψ, rfl⟩ := hy
      have hs : tsupport (CompactSchwartzTest.add φ.val ψ.val).val ⊆ positiveNormalHalfSpace n := by
        intro x hx
        rcases CompactSchwartzTest.tsupport_add_subset φ.val ψ.val hx with h | h
        · exact φ.property h
        · exact ψ.property h
      refine ⟨⟨CompactSchwartzTest.add φ.val ψ.val, hs⟩, ?_⟩
      rw [compactTestToSobolev_add, map_add]
    · intro c x _ hx
      obtain ⟨φ, rfl⟩ := hx
      have hs : tsupport (CompactSchwartzTest.smul c φ.val).val ⊆ positiveNormalHalfSpace n :=
        (CompactSchwartzTest.tsupport_smul_subset c φ.val).trans φ.property
      refine ⟨⟨CompactSchwartzTest.smul c φ.val, hs⟩, ?_⟩
      rw [compactTestToSobolev_smul, map_smul]
  · rintro ⟨φ, rfl⟩
    exact Submodule.subset_span ⟨φ, rfl⟩

lemma halfSpaceZeroBoundaryGraph_eq_closure_compactCore (n : Spatial.EuclideanSpace3) :
    (halfSpaceZeroBoundaryGraph n : Set (HalfSpaceSobolevAmbient n)) =
      closure (Set.range (fun φ : HalfSpaceCompactTest n =>
        halfSpaceSobolevRestriction n (compactTestToSobolev 1 φ.val))) := by
  change closure (halfSpaceCompactCore n : Set (HalfSpaceSobolevAmbient n)) = _
  congr 1
  ext v
  exact mem_halfSpaceCompactCore_iff n v

end Spatial.Analysis
