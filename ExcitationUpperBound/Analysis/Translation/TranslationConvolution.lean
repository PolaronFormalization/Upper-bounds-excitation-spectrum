module
public import ExcitationUpperBound.Analysis.LpTranslations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal Topology
namespace Spatial.Analysis

/-- Convolution as an integral of actual `Lᵖ` vectors; no point evaluation is used. -/
def translationConvolution (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3))
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) :
    Lp ℂ p (volume : Measure Spatial.EuclideanSpace3) :=
  ∫ a, k a • lpTranslation p a u

theorem integrable_translationConvolution (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (k : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3))
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun a => k a • lpTranslation p a u) volume := by
  have ht : Continuous (fun a : Spatial.EuclideanSpace3 => lpTranslation p a u) :=
    (continuous_lpTranslation p hp).comp (continuous_id.prodMk continuous_const)
  apply ((L1.integrable_coeFn k).norm.mul_const ‖u‖).mono'
    ((Lp.stronglyMeasurable k).smul ht.stronglyMeasurable).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun a => by
    change ‖k a • lpTranslation p a u‖ ≤ ‖k a‖ * ‖u‖
    rw [norm_smul, (lpTranslation p a).norm_map])

/-- Young's bound for the vector integral, with precisely the kernel's `L¹` norm. -/
theorem norm_translationConvolution_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3))
    (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) :
    ‖translationConvolution p k u‖ ≤ ‖k‖ * ‖u‖ := by
  calc
    ‖translationConvolution p k u‖ ≤ ∫ a, ‖k a • lpTranslation p a u‖ :=
      norm_integral_le_integral_norm _
    _ = ‖k‖ * ‖u‖ := by
      simp only [norm_smul, LinearIsometry.norm_map]
      rw [integral_mul_const, ← L1.norm_eq_integral_norm]

end Spatial.Analysis
