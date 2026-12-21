import ExcitationUpperBound.Analysis.Sobolev.SobolevWeakGraph
import ExcitationUpperBound.Analysis.CoordinateDerivativeWords
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-! Compact smooth functions, with their actual derivative coordinates, belong to the weak graph. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace LineDeriv
namespace Spatial.Analysis
namespace CompactSchwartzTest

lemma inner_toLp_coordinateDerivative (j : Fin 3) (φ f : CompactSchwartzTest) :
    ⟪toLp 2 φ, toLp 2 (coordinateDerivative j f)⟫_ℂ =
      -⟪toLp 2 (coordinateDerivative j φ), toLp 2 f⟫_ℂ := by
  have he := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left
    (μ := (volume : Measure Spatial.EuclideanSpace3)) φ.val f.val
    ((ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap)
    (momentumAxis j)
  change ⟪φ.val.toLp 2 volume,
    (LineDeriv.lineDerivOp (momentumAxis j) f.val).toLp 2 volume⟫_ℂ =
    -⟪(LineDeriv.lineDerivOp (momentumAxis j) φ.val).toLp 2 volume, f.val.toLp 2 volume⟫_ℂ
  rw [SchwartzMap.inner_toL2_toL2_eq φ.val (LineDeriv.lineDerivOp (momentumAxis j) f.val) volume,
    SchwartzMap.inner_toL2_toL2_eq (LineDeriv.lineDerivOp (momentumAxis j) φ.val) f.val volume]
  have hL (z w : ℂ) :
      ((ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap) z w =
        ⟪z, w⟫_ℂ := by
    change star z * w = w * star z
    exact mul_comm _ _
  simpa only [hL] using he


lemma inner_toLp_coordinateWordDerivative_reverse (w : List (Fin 3))
    (φ f : CompactSchwartzTest) :
    ⟪toLp 2 φ, toLp 2 (coordinateWordDerivative w f)⟫_ℂ =
      (-1 : ℂ) ^ w.length *
        ⟪toLp 2 (coordinateWordDerivative w.reverse φ), toLp 2 f⟫_ℂ := by
  induction w generalizing φ with
  | nil => simp [coordinateWordDerivative]
  | cons j w ih =>
    change ⟪toLp 2 φ, toLp 2 (coordinateDerivative j (coordinateWordDerivative w f))⟫_ℂ = _
    rw [inner_toLp_coordinateDerivative, ih]
    have hrev : coordinateWordDerivative ((j :: w).reverse) φ =
        coordinateWordDerivative w.reverse (coordinateDerivative j φ) := by
      simp only [List.reverse_cons, coordinateWordDerivative, List.foldr_append,
        List.foldr_cons, List.foldr_nil]
    rw [hrev, List.length_cons, pow_succ]
    ring

lemma inner_toLp_coordinateWordDerivative (w : List (Fin 3))
    (φ f : CompactSchwartzTest) :
    ⟪toLp 2 φ, toLp 2 (coordinateWordDerivative w f)⟫_ℂ =
      (-1 : ℂ) ^ w.length *
        ⟪toLp 2 (coordinateWordDerivative w φ), toLp 2 f⟫_ℂ := by
  rw [inner_toLp_coordinateWordDerivative_reverse,
    coordinateWordDerivative_perm (List.reverse_perm w) φ]

end CompactSchwartzTest

/-- The finite derivative tuple of an actual compact smooth test function. -/
def compactTestSobolevCoordinates (m : ℕ) (f : CompactSchwartzTest) : SobolevAmbient m :=
  WithLp.toLp 2 (fun β => CompactSchwartzTest.toLp 2 (sobolevTestDerivative β f))

lemma compactTestSobolevCoordinates_mem (m : ℕ) (f : CompactSchwartzTest) :
    compactTestSobolevCoordinates m f ∈ sobolevWeakGraph m := by
  rw [mem_sobolevWeakGraph_iff]
  intro β φ
  have he := CompactSchwartzTest.inner_toLp_coordinateWordDerivative β.word φ f
  rw [SobolevMultiIndex.word_length] at he
  simpa only [compactTestSobolevCoordinates, sobolevTestDerivative,
    ← CompactSchwartzTest.coordinateWordDerivative_eq_iterated,
    SobolevMultiIndex.zero, SobolevMultiIndex.word,
    List.replicate_zero, List.nil_append,
    CompactSchwartzTest.coordinateWordDerivative, List.foldr_nil] using he

/-- Canonical compact tests embedded in the existing closed weak Sobolev graph. -/
def compactTestToSobolev (m : ℕ) (f : CompactSchwartzTest) : SobolevWeakSpace m :=
  ⟨compactTestSobolevCoordinates m f, compactTestSobolevCoordinates_mem m f⟩

end Spatial.Analysis
