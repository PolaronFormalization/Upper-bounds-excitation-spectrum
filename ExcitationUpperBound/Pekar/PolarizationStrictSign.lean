import ExcitationUpperBound.Pekar.PolarizationKernel
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! A positive/negative pair of density-difference sets makes the exact
two-point polarization defect integral strictly positive. The positivity
uses the product of the two sets, where the diagonal is absent outright. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

/-- Product-volume positivity on the cross-sign rectangle used by the
Pekar polarization contradiction. The actual integrand is supplied by the
verified four-quadrant Coulomb formula. -/
theorem pekar_polarization_strict_integral_of_cross_sign
    (F : (Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) → ℝ)
    (hF : Integrable F (volume.prod volume)) (hFnonneg : ∀ q, 0 ≤ F q)
    (P N : Set Spatial.EuclideanSpace3)
    (hP : 0 < (volume : Measure Spatial.EuclideanSpace3) P)
    (hN : 0 < (volume : Measure Spatial.EuclideanSpace3) N)
    (hstrict : ∀ x ∈ P, ∀ y ∈ N, 0 < F (x, y)) :
    0 < ∫ q, F q ∂(volume.prod volume) := by
  apply (integral_pos_iff_support_of_nonneg hFnonneg hF).2
  have hsub : P ×ˢ N ⊆ {q | F q ≠ 0} := by
    intro q hq
    exact ne_of_gt (hstrict q.1 hq.1 q.2 hq.2)
  have hprod : 0 < (volume.prod volume) (P ×ˢ N) := by
    simpa only [Measure.prod_prod, CanonicallyOrderedAdd.mul_pos] using
      (And.intro hP hN)
  exact hprod.trans_le (measure_mono hsub)

/-- The exact half-space-restricted form consumed by the polarization
interaction defect, whose nonnegativity is only asserted on `H × H`. -/
theorem pekar_polarization_strict_setIntegral_of_cross_sign
    (F : (Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) → ℝ)
    (H P N : Set Spatial.EuclideanSpace3) (hH : MeasurableSet H)
    (hF : IntegrableOn F (H ×ˢ H)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume))
    (hFnonneg : ∀ x ∈ H, ∀ y ∈ H, 0 ≤ F (x, y))
    (hPH : P ⊆ H) (hNH : N ⊆ H)
    (hP : 0 < (volume : Measure Spatial.EuclideanSpace3) P)
    (hN : 0 < (volume : Measure Spatial.EuclideanSpace3) N)
    (hstrict : ∀ x ∈ P, ∀ y ∈ N, 0 < F (x, y)) :
    0 < ∫ q in H ×ˢ H, F q ∂((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  let S := H ×ˢ H
  let G := S.indicator F
  have hG : Integrable G ((volume : Measure Spatial.EuclideanSpace3).prod volume) :=
    hF.integrable_indicator (hH.prod hH)
  have hGnonneg (q : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) : 0 ≤ G q := by
    by_cases hq : q ∈ S
    · change 0 ≤ S.indicator F q
      rw [indicator_of_mem hq]
      exact hFnonneg q.1 hq.1 q.2 hq.2
    · change 0 ≤ S.indicator F q
      rw [indicator_of_notMem hq]
  have hGstrict : ∀ x ∈ P, ∀ y ∈ N, 0 < G (x, y) := by
    intro x hx y hy
    change 0 < S.indicator F (x, y)
    rw [indicator_of_mem (show (x, y) ∈ S from ⟨hPH hx, hNH hy⟩)]
    exact hstrict x hx y hy
  have hp := pekar_polarization_strict_integral_of_cross_sign G hG hGnonneg
    P N hP hN hGstrict
  change 0 < ∫ q, S.indicator F q ∂((volume : Measure Spatial.EuclideanSpace3).prod volume) at hp
  rw [integral_indicator (hH.prod hH)] at hp
  exact hp

end Spatial.Analysis
