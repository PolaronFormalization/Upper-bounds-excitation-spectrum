import ExcitationUpperBound.Analysis.CompactSobolevCoordinateBound
import ExcitationUpperBound.Analysis.LoomisWhitneyIntegral
import ExcitationUpperBound.Analysis.EuclideanTripleCoordinates

/-! The elementary compact-test three-halves Sobolev integral bound.
All changes of integration order are Tonelli statements for nonnegative functions. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Spatial.Analysis

abbrev sobolevTriplePoint (x y z : ℝ) : Spatial.EuclideanSpace3 :=
  euclideanTripleEquiv (x, (y, z))

private lemma triple_line_zero (j : Fin 3) (x y z t : ℝ) :
    sobolevTriplePoint (if j = 0 then 0 else x) (if j = 1 then 0 else y)
      (if j = 2 then 0 else z) + t • momentumAxis j =
    sobolevTriplePoint (if j = 0 then t else x) (if j = 1 then t else y)
      (if j = 2 then t else z) := by
  ext i
  fin_cases j <;> fin_cases i <;>
    simp [sobolevTriplePoint, momentumAxis]

/-- Tonelli through the already proved measure-preserving coordinate identification. -/
lemma lintegral_sobolevTriplePoint (F : Spatial.EuclideanSpace3 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p) = ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ z : ℝ, F (sobolevTriplePoint x y z) := by
  have ht : Measurable (fun p : ℝ × (ℝ × ℝ) => F (euclideanTripleEquiv p)) :=
    hF.comp euclideanTripleEquiv.measurable
  rw [← measurePreserving_euclideanTripleEquiv.lintegral_comp hF]
  change (∫⁻ p : ℝ × (ℝ × ℝ), F (euclideanTripleEquiv p)
    ∂(volume.prod (volume.prod volume))) = _
  rw [lintegral_prod _ ht.aemeasurable]
  apply lintegral_congr
  intro x
  exact lintegral_prod _ ((ht.comp (measurable_const.prodMk measurable_id)).aemeasurable)

lemma lintegral_sobolevTriplePoint_xzy (F : Spatial.EuclideanSpace3 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x : ℝ, ∫⁻ z : ℝ, ∫⁻ y : ℝ, F (sobolevTriplePoint x y z)) = ∫⁻ p, F p := by
  rw [lintegral_sobolevTriplePoint F hF]
  apply lintegral_congr
  intro x
  apply lintegral_lintegral_swap
  exact (hF.comp (euclideanTripleEquiv.measurable.comp (by fun_prop))).aemeasurable

lemma lintegral_sobolevTriplePoint_yzx (F : Spatial.EuclideanSpace3 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y : ℝ, ∫⁻ z : ℝ, ∫⁻ x : ℝ, F (sobolevTriplePoint x y z)) = ∫⁻ p, F p := by
  have ht : Measurable (fun p : ℝ × (ℝ × ℝ) => F (euclideanTripleEquiv p)) :=
    hF.comp euclideanTripleEquiv.measurable
  have hm : Measurable (fun p : ℝ × ℝ => ∫⁻ x : ℝ, F (euclideanTripleEquiv (x, p))) :=
    ht.lintegral_prod_left'
  calc
    _ = ∫⁻ p : ℝ × ℝ, ∫⁻ x : ℝ, F (euclideanTripleEquiv (x, p)) :=
      (lintegral_prod _ hm.aemeasurable).symm
    _ = ∫⁻ p : ℝ × (ℝ × ℝ), F (euclideanTripleEquiv p) :=
      (lintegral_prod_symm _ ht.aemeasurable).symm
    _ = _ := measurePreserving_euclideanTripleEquiv.lintegral_comp hF

/-- The actual coordinate derivative's nonnegative measurable norm profile. -/
def compactSobolevDerivativeNorm (φ : CompactSchwartzTest) (j : Fin 3)
    (p : Spatial.EuclideanSpace3) : ℝ≥0∞ :=
  ‖(CompactSchwartzTest.coordinateDerivative j φ).val p‖ₑ

lemma measurable_compactSobolevDerivativeNorm (φ : CompactSchwartzTest) (j : Fin 3) :
    Measurable (compactSobolevDerivativeNorm φ j) :=
  (CompactSchwartzTest.coordinateDerivative j φ).val.continuous.measurable.eNorm

def compactSobolevPair0 (φ : CompactSchwartzTest) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, compactSobolevDerivativeNorm φ 0 (sobolevTriplePoint t p.1 p.2)
def compactSobolevPair1 (φ : CompactSchwartzTest) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, compactSobolevDerivativeNorm φ 1 (sobolevTriplePoint p.1 t p.2)
def compactSobolevPair2 (φ : CompactSchwartzTest) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, compactSobolevDerivativeNorm φ 2 (sobolevTriplePoint p.1 p.2 t)

lemma measurable_compactSobolevPair0 (φ : CompactSchwartzTest) : Measurable (compactSobolevPair0 φ) :=
  ((measurable_compactSobolevDerivativeNorm φ 0).comp euclideanTripleEquiv.measurable).lintegral_prod_left'
lemma measurable_compactSobolevPair1 (φ : CompactSchwartzTest) : Measurable (compactSobolevPair1 φ) := by
  change Measurable (fun p : ℝ × ℝ => ∫⁻ t : ℝ,
    compactSobolevDerivativeNorm φ 1 (euclideanTripleEquiv (p.1, (t, p.2))))
  have h : Measurable (fun q : ℝ × (ℝ × ℝ) =>
      compactSobolevDerivativeNorm φ 1 (euclideanTripleEquiv (q.2.1, (q.1, q.2.2)))) :=
    (measurable_compactSobolevDerivativeNorm φ 1).comp
      (euclideanTripleEquiv.measurable.comp (by fun_prop))
  exact h.lintegral_prod_left' 
lemma measurable_compactSobolevPair2 (φ : CompactSchwartzTest) : Measurable (compactSobolevPair2 φ) := by
  change Measurable (fun p : ℝ × ℝ => ∫⁻ t : ℝ,
    compactSobolevDerivativeNorm φ 2 (euclideanTripleEquiv (p.1, (p.2, t))))
  have h : Measurable (fun q : ℝ × (ℝ × ℝ) =>
      compactSobolevDerivativeNorm φ 2 (euclideanTripleEquiv (q.2.1, (q.2.2, q.1)))) :=
    (measurable_compactSobolevDerivativeNorm φ 2).comp
      (euclideanTripleEquiv.measurable.comp (by fun_prop))
  exact h.lintegral_prod_left' 

private lemma compact_line_eNorm_bound (φ : CompactSchwartzTest) (j : Fin 3)
    (p : Spatial.EuclideanSpace3) (t : ℝ) :
    ‖φ.val (p + t • momentumAxis j)‖ₑ ≤
      ∫⁻ s : ℝ, compactSobolevDerivativeNorm φ j (p + s • momentumAxis j) := by
  have h := (compact_coordinate_line_contDiff φ j p).norm_le_integral_norm_deriv_of_hasCompactSupport
    (compact_coordinate_line_hasCompactSupport φ j p) t
  simp_rw [compact_coordinate_line_deriv φ j p] at h
  have he := ENNReal.ofReal_le_ofReal h
  rw [ofReal_integral_norm_eq_lintegral_eNorm (integrable_compact_coordinate_line_derivative φ j p)] at he
  simpa only [ofReal_norm, compactSobolevDerivativeNorm, CompactSchwartzTest.coordinateDerivative_apply] using he

lemma compactSobolev_pair_bounds (φ : CompactSchwartzTest) (x y z : ℝ) :
    ‖φ.val (sobolevTriplePoint x y z)‖ₑ ≤ compactSobolevPair0 φ (y, z) ∧
    ‖φ.val (sobolevTriplePoint x y z)‖ₑ ≤ compactSobolevPair1 φ (x, z) ∧
    ‖φ.val (sobolevTriplePoint x y z)‖ₑ ≤ compactSobolevPair2 φ (x, y) := by
  constructor
  · have hl (t : ℝ) : sobolevTriplePoint 0 y z + t • momentumAxis 0 = sobolevTriplePoint t y z := by
      simpa using triple_line_zero 0 0 y z t
    simpa only [hl, compactSobolevPair0] using
      compact_line_eNorm_bound φ 0 (sobolevTriplePoint 0 y z) x
  constructor
  · have hl (t : ℝ) : sobolevTriplePoint x 0 z + t • momentumAxis 1 = sobolevTriplePoint x t z := by
      simpa using triple_line_zero 1 x 0 z t
    simpa only [hl, compactSobolevPair1] using
      compact_line_eNorm_bound φ 1 (sobolevTriplePoint x 0 z) y
  · have hl (t : ℝ) : sobolevTriplePoint x y 0 + t • momentumAxis 2 = sobolevTriplePoint x y t := by
      simpa using triple_line_zero 2 x y 0 t
    simpa only [hl, compactSobolevPair2] using
      compact_line_eNorm_bound φ 2 (sobolevTriplePoint x y 0) z

lemma compactSobolevPair0_total (φ : CompactSchwartzTest) :
    (∫⁻ y : ℝ, ∫⁻ z : ℝ, compactSobolevPair0 φ (y, z)) =
      ∫⁻ p, compactSobolevDerivativeNorm φ 0 p :=
  lintegral_sobolevTriplePoint_yzx _ (measurable_compactSobolevDerivativeNorm φ 0)
lemma compactSobolevPair1_total (φ : CompactSchwartzTest) :
    (∫⁻ x : ℝ, ∫⁻ z : ℝ, compactSobolevPair1 φ (x, z)) =
      ∫⁻ p, compactSobolevDerivativeNorm φ 1 p :=
  lintegral_sobolevTriplePoint_xzy _ (measurable_compactSobolevDerivativeNorm φ 1)
lemma compactSobolevPair2_total (φ : CompactSchwartzTest) :
    (∫⁻ x : ℝ, ∫⁻ y : ℝ, compactSobolevPair2 φ (x, y)) =
      ∫⁻ p, compactSobolevDerivativeNorm φ 2 p :=
  (lintegral_sobolevTriplePoint _ (measurable_compactSobolevDerivativeNorm φ 2)).symm

/-- The exact compact-test `3/2` integral inequality, before any real-power conversion to an `Lp` norm. -/
theorem compactSobolev_three_halves_integral (φ : CompactSchwartzTest) :
    (∫⁻ p : Spatial.EuclideanSpace3, ‖φ.val p‖ₑ ^ (3 / 2 : ℝ)) ≤
      (∫⁻ p, compactSobolevDerivativeNorm φ 0 p) ^ (1 / 2 : ℝ) *
        (∫⁻ p, compactSobolevDerivativeNorm φ 1 p) ^ (1 / 2 : ℝ) *
        (∫⁻ p, compactSobolevDerivativeNorm φ 2 p) ^ (1 / 2 : ℝ) := by
  have hm : Measurable (fun p : Spatial.EuclideanSpace3 => ‖φ.val p‖ₑ ^ (3 / 2 : ℝ)) :=
    (ENNReal.continuous_rpow_const (y := (3 / 2 : ℝ))).measurable.comp φ.val.continuous.measurable.eNorm
  rw [lintegral_sobolevTriplePoint _ hm]
  have hpoint (x y z : ℝ) : ‖φ.val (sobolevTriplePoint x y z)‖ₑ ^ (3 / 2 : ℝ) ≤
      (compactSobolevPair2 φ (x, y) * compactSobolevPair1 φ (x, z) *
        compactSobolevPair0 φ (y, z)) ^ (1 / 2 : ℝ) := by
    obtain ⟨h0, h1, h2⟩ := compactSobolev_pair_bounds φ x y z
    have hp := ENNReal.rpow_le_rpow (mul_le_mul' (mul_le_mul' h2 h1) h0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have he (u : ℝ≥0∞) : (u * u * u) ^ (1 / 2 : ℝ) = u ^ (3 / 2 : ℝ) := by
      rw [show u * u * u = u ^ 3 by simp [pow_succ], ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    simpa only [he] using hp
  calc
    _ ≤ ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ z : ℝ,
        (compactSobolevPair2 φ (x, y) * compactSobolevPair1 φ (x, z) *
          compactSobolevPair0 φ (y, z)) ^ (1 / 2 : ℝ) :=
      lintegral_mono (fun x => lintegral_mono (fun y => lintegral_mono (fun z => hpoint x y z)))
    _ ≤ (∫⁻ x : ℝ, ∫⁻ y : ℝ, compactSobolevPair2 φ (x, y)) ^ (1 / 2 : ℝ) *
        (∫⁻ x : ℝ, ∫⁻ z : ℝ, compactSobolevPair1 φ (x, z)) ^ (1 / 2 : ℝ) *
        (∫⁻ y : ℝ, ∫⁻ z : ℝ, compactSobolevPair0 φ (y, z)) ^ (1 / 2 : ℝ) :=
      lintegral_loomisWhitney_three volume volume volume
        (fun p => compactSobolevPair2 φ (p.2, p.1))
        (fun p => compactSobolevPair1 φ (p.2, p.1))
        (fun p => compactSobolevPair0 φ (p.2, p.1))
        ((measurable_compactSobolevPair2 φ).comp measurable_swap)
        ((measurable_compactSobolevPair1 φ).comp measurable_swap)
        ((measurable_compactSobolevPair0 φ).comp measurable_swap)
    _ = _ := by
      rw [compactSobolevPair0_total, compactSobolevPair1_total, compactSobolevPair2_total]
      ac_rfl

end Spatial.Analysis
