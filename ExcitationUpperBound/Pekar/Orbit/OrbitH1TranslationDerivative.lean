import ExcitationUpperBound.Pekar.Orbit.OrbitL2TranslationDerivative
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderTwoDerivatives
import ExcitationUpperBound.Analysis.Sobolev.SobolevCoordinateDerivatives
import ExcitationUpperBound.Pekar.ComplexSmoothness

/-! Spatial orbit differentiation in the original H¹ graph. The second
weak coordinates supply an actual graph-valued derivative candidate, and
the established L² translation derivative is assembled coordinatewise. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- The value and first coordinates of an H² graph in the original H¹ graph. -/
def sobolevOrderTwoValue (g : SobolevWeakSpace 2) : SobolevWeakSpace 1 :=
  sobolevOrderOneOfWeakDerivatives (g.val (SobolevMultiIndex.zero 2))
    (fun j => g.val (sobolevOrderTwoFirstIndex j))
    (fun j φ => sobolevWeakSpace_adjacent_identity g
      (SobolevMultiIndex.zero 2) j (by
        simp [SobolevMultiIndex.degree, SobolevMultiIndex.zero]) φ)

@[simp] lemma sobolevOrderTwoValue_zero (g : SobolevWeakSpace 2) :
    (sobolevOrderTwoValue g).val (SobolevMultiIndex.zero 1) =
      g.val (SobolevMultiIndex.zero 2) := sobolevOrderOneCoordinates_zero _ _

@[simp] lemma sobolevOrderTwoValue_first (g : SobolevWeakSpace 2) (j : Fin 3) :
    (sobolevOrderTwoValue g).val (sobolevFirstIndex j) =
      g.val (sobolevOrderTwoFirstIndex j) := sobolevOrderOneCoordinates_first _ _ _

private lemma orderTwo_second_comm (j k : Fin 3) :
    (sobolevOrderTwoFirstIndex j).increment k (by simp) =
      (sobolevOrderTwoFirstIndex k).increment j (by simp) := by
  apply Subtype.ext
  funext i
  change (0 + (if i = j then 1 else 0)) + (if i = k then 1 else 0) =
    (0 + (if i = k then 1 else 0)) + (if i = j then 1 else 0)
  omega

/-- Translation of an H² vector is differentiable in the actual H¹ norm,
with the negative first weak derivative as spatial generator. -/
theorem sobolevOrderTwo_translation_axis_hasDerivAt (g : SobolevWeakSpace 2)
    (j : Fin 3) (a : Spatial.EuclideanSpace3) :
    HasDerivAt (fun t : ℝ => sobolevTranslation 1 (a + t • momentumAxis j)
      (sobolevOrderTwoValue g))
      (-sobolevTranslation 1 a (sobolevOrderTwoDerivative g j)) 0 := by
  apply sobolev_hasDerivAt_of_coordinates
  intro β
  obtain ⟨o, rfl⟩ := sobolevOrderOneIndexEquiv.surjective β
  cases o with
  | none =>
    change HasDerivAt (fun t : ℝ => lpTranslation 2 (a + t • momentumAxis j)
      ((sobolevOrderTwoValue g).val (SobolevMultiIndex.zero 1)))
      (-lpTranslation 2 a ((sobolevOrderTwoDerivative g j).val
        (SobolevMultiIndex.zero 1))) 0
    simpa only [sobolevOrderTwoValue_zero, sobolevOrderTwoValue_first,
      sobolevOrderTwoDerivative_zero] using
      lpTranslation_sobolev_axis_hasDerivAt (sobolevOrderTwoValue g) j a
  | some k =>
    change HasDerivAt (fun t : ℝ => lpTranslation 2 (a + t • momentumAxis j)
      ((sobolevOrderTwoValue g).val (sobolevFirstIndex k)))
      (-lpTranslation 2 a ((sobolevOrderTwoDerivative g j).val
        (sobolevFirstIndex k))) 0
    simpa only [sobolevOrderTwoValue_first, sobolevOrderTwoDerivative_zero,
      sobolevOrderTwoDerivative_first, orderTwo_second_comm j k] using
      lpTranslation_sobolev_axis_hasDerivAt (sobolevOrderTwoDerivative g k) j a

/-- The single chosen minimizer has genuine H¹ spatial generators, with
their exact original L² weak-derivative coordinates. -/
theorem exists_pekarCenteredMinimizer_spatial_generators :
    ∃ d : Fin 3 → SobolevWeakSpace 1,
      (∀ j, (d j).val (SobolevMultiIndex.zero 1) =
        -pekarCenteredMinimizer.val (sobolevFirstIndex j)) ∧
      ∀ j a, HasDerivAt (fun t : ℝ => sobolevTranslation 1
        (a + t • momentumAxis j) pekarCenteredMinimizer)
        (sobolevTranslation 1 a (d j)) 0 := by
  obtain ⟨g, hg⟩ := exists_pekar_complex_minimizer_all_sobolev
    pekarCenteredMinimizer pekarCenteredMinimizer_mass pekarCenteredMinimizer_energy 2
  have hv : sobolevOrderTwoValue g = pekarCenteredMinimizer := by
    apply sobolevWeakSpace_zeroth_injective 1
    simpa only [sobolevOrderTwoValue_zero] using hg
  refine ⟨fun j => -sobolevOrderTwoDerivative g j, ?_, ?_⟩
  · intro j
    change -(sobolevOrderTwoDerivative g j).val (SobolevMultiIndex.zero 1) = _
    rw [sobolevOrderTwoDerivative_zero]
    have hfirst := congrArg (fun v : SobolevWeakSpace 1 => v.val (sobolevFirstIndex j)) hv
    rw [sobolevOrderTwoValue_first] at hfirst
    rw [hfirst]
  · intro j a
    have hd := sobolevOrderTwo_translation_axis_hasDerivAt g j a
    rw [hv] at hd
    simpa only [(sobolevTranslation 1 a).map_neg] using hd

end Spatial.Analysis
