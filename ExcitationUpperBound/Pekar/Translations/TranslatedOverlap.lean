import ExcitationUpperBound.Analysis.CenteredMeasureOverlapBound
import ExcitationUpperBound.Pekar.CenteringPolynomial
noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

def pekarTranslatedOverlap (ν : Measure Spatial.EuclideanSpace3) (q : Spatial.EuclideanSpace3) : ℝ :=
  ∫ y, pekarFieldSquareValue y ∂translatedProbabilityMeasure q ν

theorem pekarTranslatedOverlap_eq_shift (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
    (q : Spatial.EuclideanSpace3) : pekarTranslatedOverlap ν q = ∫ y, pekarFieldSquareValue (y+q) ∂ν := by
  obtain ⟨A,L,hA,hL⟩ := pekarFieldSquareValue_bounded_lipschitz
  exact integral_map ((continuous_id.add continuous_const).measurable.aemeasurable)
    hL.continuous.aestronglyMeasurable

theorem pekarTranslatedOverlap_continuous (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] :
    Continuous (pekarTranslatedOverlap ν) := by
  obtain ⟨A,L,hA,hL⟩ := pekarFieldSquareValue_bounded_lipschitz
  have hLip : LipschitzWith ⟨(L:ℝ)*ν.real Set.univ,mul_nonneg L.coe_nonneg measureReal_nonneg⟩
      (pekarTranslatedOverlap ν) := by
    apply LipschitzWith.of_dist_le_mul
    intro q r
    change |pekarTranslatedOverlap ν q-pekarTranslatedOverlap ν r| ≤ ((L:ℝ)*ν.real Set.univ)*dist q r
    have h := integral_bounded_lipschitz_parameter_shift pekarFieldSquareValue A L hA hL ν (-q) (-r)
    simpa only [Real.dist_eq,pekarTranslatedOverlap_eq_shift,sub_neg_eq_add,dist_neg_neg,NNReal.coe_mk] using h
  exact hLip.continuous

theorem pekarTranslatedOverlap_mass_constant :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (q : Spatial.EuclideanSpace3), |pekarTranslatedOverlap ν q| ≤ A*ν.real Set.univ := by
  obtain ⟨A,L,hA,hL⟩ := pekarFieldSquareValue_bounded_lipschitz
  refine ⟨A,A.coe_nonneg,?_⟩
  intro ν hν q
  letI := hν
  rw [pekarTranslatedOverlap_eq_shift]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => pekarFieldSquareValue (y+q))
      (C := (A:ℝ)) (ae_of_all ν (fun y => by simpa only [Real.norm_eq_abs] using hA (y+q))))

end Spatial.Analysis
