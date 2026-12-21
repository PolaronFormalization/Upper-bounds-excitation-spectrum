import ExcitationUpperBound.Analysis.RationalBoxFieldDensity
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Gram--Schmidt on the prescribed rational-box enumeration. Zero
residuals are removed explicitly; no unrelated separable Hilbert basis is
substituted. Natural-order enumeration of the surviving indices is a
subsequent step after their infinitude is proved. -/
noncomputable section
open MeasureTheory Set Submodule InnerProductSpace
open scoped InnerProductSpace
namespace Spatial.Analysis

private local instance : Nonempty RationalFieldBoxIndex :=
  ⟨⟨(fun _ => 0, fun _ => 1), by intro j; norm_num⟩⟩

/-- Fix an enumeration of all literal rational rectangular boxes. -/
def rationalFieldBoxEnumeration : ℕ → RationalFieldBoxIndex :=
  (exists_surjective_nat RationalFieldBoxIndex).choose

lemma rationalFieldBoxEnumeration_surjective : Function.Surjective rationalFieldBoxEnumeration :=
  (exists_surjective_nat RationalFieldBoxIndex).choose_spec

def rationalFieldBoxSequence (n : ℕ) :
    Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3) :=
  rationalFieldBoxIndicator (rationalFieldBoxEnumeration n)

lemma range_rationalFieldBoxSequence :
    Set.range rationalFieldBoxSequence = Set.range rationalFieldBoxIndicator := by
  ext f
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨rationalFieldBoxEnumeration n, rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨n, rfl⟩ := rationalFieldBoxEnumeration_surjective q
    exact ⟨n, rfl⟩

/-- The normalized residual at the original enumeration index. -/
def rationalBoxGramSchmidtVector (n : ℕ) :
    Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3) :=
  gramSchmidtNormed ℝ rationalFieldBoxSequence n

abbrev RationalBoxGramSchmidtIndex := {n : ℕ // rationalBoxGramSchmidtVector n ≠ 0}

def rationalBoxGramSchmidtFamily (i : RationalBoxGramSchmidtIndex) :
    Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3) := rationalBoxGramSchmidtVector i

lemma orthonormal_rationalBoxGramSchmidtFamily :
    Orthonormal ℝ rationalBoxGramSchmidtFamily :=
  gramSchmidtNormed_orthonormal' (𝕜 := ℝ) rationalFieldBoxSequence

lemma span_rationalBoxGramSchmidtFamily :
    Submodule.span ℝ (Set.range rationalBoxGramSchmidtFamily) =
      Submodule.span ℝ (Set.range rationalFieldBoxIndicator) := by
  have hremove : Submodule.span ℝ (Set.range rationalBoxGramSchmidtFamily) =
      Submodule.span ℝ (Set.range rationalBoxGramSchmidtVector) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro f ⟨i, rfl⟩
      exact ⟨i.val, rfl⟩
    · apply Submodule.span_le.mpr
      rintro f ⟨n, rfl⟩
      by_cases hz : rationalBoxGramSchmidtVector n = 0
      · rw [hz]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨n, hz⟩, rfl⟩
  rw [hremove]
  change Submodule.span ℝ (Set.range (gramSchmidtNormed ℝ rationalFieldBoxSequence)) = _
  rw [span_gramSchmidtNormed_range, span_gramSchmidt, range_rationalFieldBoxSequence]

lemma rationalBoxGramSchmidtFamily_denseSpan :
    (Submodule.span ℝ (Set.range rationalBoxGramSchmidtFamily)).topologicalClosure = ⊤ := by
  rw [span_rationalBoxGramSchmidtFamily, rationalFieldBoxIndicator_denseSpan]

/-- The actual Hilbert basis consists precisely of the nonzero normalized
residuals of the rational-box sequence. -/
def rationalBoxHilbertBasis : HilbertBasis RationalBoxGramSchmidtIndex ℝ
    (Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :=
  HilbertBasis.mk orthonormal_rationalBoxGramSchmidtFamily
    (by rw [rationalBoxGramSchmidtFamily_denseSpan])

@[simp] lemma rationalBoxHilbertBasis_apply (i : RationalBoxGramSchmidtIndex) :
    rationalBoxHilbertBasis i = rationalBoxGramSchmidtVector i := by
  exact congrFun (HilbertBasis.coe_mk orthonormal_rationalBoxGramSchmidtFamily
    (by rw [rationalBoxGramSchmidtFamily_denseSpan])) i

end Spatial.Analysis
