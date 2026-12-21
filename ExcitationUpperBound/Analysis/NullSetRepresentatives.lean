module
public import StrongCoupling.Spatial.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis

/-- The nonnegative Lebesgue integral detects a.e. zero, without an integrability assumption. -/
theorem lintegral_volume_eq_zero_iff {f : Spatial.EuclideanSpace3 → ℝ≥0∞}
    (hf : Measurable f) : (∫⁻ x, f x ∂volume) = 0 ↔ f =ᵐ[volume] 0 :=
  lintegral_eq_zero_iff' hf.aemeasurable

/-- For real Bochner integrals, integrability is essential to the zero criterion. -/
theorem integral_volume_eq_zero_iff {f : Spatial.EuclideanSpace3 → ℝ}
    (hf : 0 ≤ f) (hi : Integrable f volume) :
    (∫ x, f x ∂volume) = 0 ↔ f =ᵐ[volume] 0 :=
  integral_eq_zero_iff_of_nonneg hf hi

/-- Continuous representatives equal almost everywhere are equal everywhere. -/
theorem continuous_eq_of_ae_eq_volume {F : Type*} [TopologicalSpace F] [T2Space F]
    {f g : Spatial.EuclideanSpace3 → F} (hf : Continuous f) (hg : Continuous g)
    (h : f =ᵐ[volume] g) : f = g :=
  (Continuous.ae_eq_iff_eq volume hf hg).mp h

/-- Pointwise positivity of a continuous function forces a positive extended integral. -/
theorem lintegral_ofReal_volume_pos {f : Spatial.EuclideanSpace3 → ℝ}
    (hf : Continuous f) {x : Spatial.EuclideanSpace3} (hx : 0 < f x) :
    0 < ∫⁻ y, ENNReal.ofReal (f y) ∂volume := by
  have hc := ENNReal.continuous_ofReal.comp hf
  apply (lintegral_pos_iff_support hc.measurable).mpr
  exact IsOpen.measure_pos volume hc.isOpen_support
    ⟨x, ne_of_gt (ENNReal.ofReal_pos.mpr hx)⟩

/-- Pointwise positivity also forces a positive real integral when it is integrable. -/
theorem integral_volume_pos {f : Spatial.EuclideanSpace3 → ℝ}
    (hf : Continuous f) (hi : Integrable f volume) (hn : 0 ≤ f)
    {x : Spatial.EuclideanSpace3} (hx : 0 < f x) : 0 < ∫ y, f y ∂volume :=
  integral_pos_of_integrable_nonneg_ne_zero hf hi hn (ne_of_gt hx)

end Spatial.Analysis
