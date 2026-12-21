import ExcitationUpperBound.Analysis.CoordinateIntervalPoincare
import ExcitationUpperBound.Analysis.CompactSobolevCoordinateBound
import ExcitationUpperBound.Analysis.EuclideanTripleCoordinates

/-! Coordinate-line and rectilinear-path estimates for `lem:v4-local-rellich`.
The cube is a subset of the existing E3 space. The exact three-step estimate
below is the pointwise precursor to the double-integral `3h^5` bound;
no integrated cube Poincaré inequality is asserted in this module yet. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace ContDiff

/-- Enlarge a coordinate-line FTC estimate to a fixed enclosing interval. -/
lemma norm_sub_sq_le_interval_energy_of_mem {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    {a b p q : ℝ} (hab : a ≤ b) (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) :
    ‖f q - f p‖ ^ 2 ≤ (b - a) * (∫ t in a..b, ‖deriv f t‖ ^ 2) := by
  have henergy : 0 ≤ ∫ t in a..b, ‖deriv f t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
  have hordered (p q : ℝ) (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hpq : p ≤ q) :
      ‖f q - f p‖ ^ 2 ≤ (b - a) * (∫ t in a..b, ‖deriv f t‖ ^ 2) := by
    have hs := hf.norm_sub_sq_le_length_mul_integral_deriv_sq hpq
    have hm := intervalIntegral.integral_mono_interval hp.1 hpq hq.2
      (Filter.Eventually.of_forall (fun t => sq_nonneg ‖deriv f t‖))
      (hf.intervalIntegrable_deriv_sq_norm a b)
    exact (hs.trans (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hpq))).trans
      (mul_le_mul_of_nonneg_right (by linarith [hp.1, hq.2]) henergy)
  rcases le_total p q with hpq | hqp
  · exact hordered p q hp hq hpq
  · simpa only [norm_sub_rev] using hordered q p hq hp hqp

end ContDiff

namespace Spatial.Analysis

/-- The closed axis-parallel cube with common coordinate interval `[a,b]`. -/
def coordinateCube (a b : ℝ) : Set Spatial.EuclideanSpace3 :=
  {x | ∀ j : Fin 3, x j ∈ Icc a b}

lemma isClosed_coordinateCube (a b : ℝ) : IsClosed (coordinateCube a b) := by
  have he : coordinateCube a b =
      ⋂ j : Fin 3, {x : Spatial.EuclideanSpace3 | a ≤ x j ∧ x j ≤ b} := by
    ext x
    simp only [coordinateCube, mem_setOf_eq, mem_iInter, mem_Icc]
  rw [he]
  apply isClosed_iInter
  intro j
  change IsClosed ({x : Spatial.EuclideanSpace3 | a ≤ x j} ∩ {x | x j ≤ b})
  have hc : Continuous (fun x : Spatial.EuclideanSpace3 => x j) :=
    (EuclideanSpace.proj j : Spatial.EuclideanSpace3 →L[ℝ] ℝ).continuous
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

lemma euclideanTripleEquiv_preimage_coordinateCube (a b : ℝ) :
    euclideanTripleEquiv ⁻¹' coordinateCube a b = Icc a b ×ˢ (Icc a b ×ˢ Icc a b) := by
  ext t
  change (∀ j : Fin 3, euclideanTripleEquiv t j ∈ Icc a b) ↔
    (t.1 ∈ Icc a b ∧ t.2.1 ∈ Icc a b ∧ t.2.2 ∈ Icc a b)
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2

/-- Replace one coordinate without changing the ambient carrier. -/
def coordinateReplace (j : Fin 3) (x : Spatial.EuclideanSpace3) (t : ℝ) : Spatial.EuclideanSpace3 :=
  x + (t - x j) • momentumAxis j

lemma coordinateReplace_apply (j i : Fin 3) (x : Spatial.EuclideanSpace3) (t : ℝ) :
    coordinateReplace j x t i = if i = j then t else x i := by
  by_cases hij : i = j
  · subst i
    simp [coordinateReplace, momentumAxis, EuclideanSpace.single]
  · simp [coordinateReplace, momentumAxis, EuclideanSpace.single, hij]

@[simp] lemma coordinateReplace_self (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    coordinateReplace j x (x j) = x := by simp [coordinateReplace]

lemma coordinateReplace_mem_cube {a b : ℝ} {x : Spatial.EuclideanSpace3}
    (hx : x ∈ coordinateCube a b) (j : Fin 3) {t : ℝ} (ht : t ∈ Icc a b) :
    coordinateReplace j x t ∈ coordinateCube a b := by
  intro i
  rw [coordinateReplace_apply]
  split_ifs
  · exact ht
  · exact hx i

lemma coordinateReplace_hasDerivAt (j : Fin 3) (x : Spatial.EuclideanSpace3) (t : ℝ) :
    HasDerivAt (coordinateReplace j x) (momentumAxis j) t := by
  unfold coordinateReplace
  convert ((((hasDerivAt_id t).sub_const (x j)).smul_const (momentumAxis j)).const_add x) using 1
  <;> simp only [id_eq, one_smul]

lemma coordinateReplace_contDiff (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    ContDiff ℝ 1 (coordinateReplace j x) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)

lemma deriv_comp_coordinateReplace {u : Spatial.EuclideanSpace3 → ℂ}
    (hu : ContDiff ℝ 1 u) (j : Fin 3) (x : Spatial.EuclideanSpace3) (t : ℝ) :
    deriv (fun s => u (coordinateReplace j x s)) t =
      fderiv ℝ u (coordinateReplace j x t) (momentumAxis j) :=
  (((hu.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t
    (coordinateReplace_hasDerivAt j x t)).deriv

/-- The actual squared derivative integrated along the selected cube coordinate. -/
def cubeCoordinateEnergy (u : Spatial.EuclideanSpace3 → ℂ) (a b : ℝ)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) : ℝ :=
  ∫ t in Icc a b, ‖fderiv ℝ u (coordinateReplace j x t) (momentumAxis j)‖ ^ 2

lemma coordinateReplace_difference_sq_le {u : Spatial.EuclideanSpace3 → ℂ}
    (hu : ContDiff ℝ 1 u) {a b : ℝ} (hab : a ≤ b)
    {x : Spatial.EuclideanSpace3} (hx : x ∈ coordinateCube a b)
    (j : Fin 3) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖u x - u (coordinateReplace j x t)‖ ^ 2 ≤
      (b - a) * cubeCoordinateEnergy u a b j x := by
  have hline : ContDiff ℝ 1 (fun s : ℝ => u (coordinateReplace j x s)) :=
    hu.comp (coordinateReplace_contDiff j x)
  have hs := hline.norm_sub_sq_le_interval_energy_of_mem hab (hx j) ht
  simp_rw [deriv_comp_coordinateReplace hu j x] at hs
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at hs
  simpa only [coordinateReplace_self, norm_sub_rev, cubeCoordinateEnergy] using hs

/-- Three coordinate changes terminate at the prescribed actual spatial point. -/
lemma coordinateReplace_three (x y : Spatial.EuclideanSpace3) :
    coordinateReplace 2 (coordinateReplace 1 (coordinateReplace 0 x (y 0)) (y 1)) (y 2) = y := by
  ext i
  fin_cases i <;> simp [coordinateReplace_apply]

/-- The exact pointwise rectilinear bound whose double integral gives `3h^5`.
The intermediate points stay inside the same actual cube. -/
theorem cube_rectilinear_difference_sq_le {u : Spatial.EuclideanSpace3 → ℂ}
    (hu : ContDiff ℝ 1 u) {a b : ℝ} (hab : a ≤ b)
    {x y : Spatial.EuclideanSpace3}
    (hx : x ∈ coordinateCube a b) (hy : y ∈ coordinateCube a b) :
    ‖u x - u y‖ ^ 2 ≤ 3 * (b - a) *
      (cubeCoordinateEnergy u a b 0 x +
        cubeCoordinateEnergy u a b 1 (coordinateReplace 0 x (y 0)) +
        cubeCoordinateEnergy u a b 2 (coordinateReplace 1 (coordinateReplace 0 x (y 0)) (y 1))) := by
  let p := coordinateReplace 0 x (y 0)
  let q := coordinateReplace 1 p (y 1)
  have hp : p ∈ coordinateCube a b := coordinateReplace_mem_cube hx 0 (hy 0)
  have hq : q ∈ coordinateCube a b := coordinateReplace_mem_cube hp 1 (hy 1)
  have h0 := coordinateReplace_difference_sq_le hu hab hx 0 (hy 0)
  have h1 := coordinateReplace_difference_sq_le hu hab hp 1 (hy 1)
  have h2 := coordinateReplace_difference_sq_le hu hab hq 2 (hy 2)
  have hfinal : coordinateReplace 2 q (y 2) = y := coordinateReplace_three x y
  rw [hfinal] at h2
  have ht : ‖u x - u y‖ ≤ ‖u x - u p‖ + ‖u p - u q‖ + ‖u q - u y‖ := by
    calc
      ‖u x - u y‖ = ‖(u x - u p) + (u p - u q) + (u q - u y)‖ := by congr 1; abel
      _ ≤ _ := norm_add₃_le
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ht
  have hsum : ‖u x - u y‖ ^ 2 ≤
      3 * (‖u x - u p‖ ^ 2 + ‖u p - u q‖ ^ 2 + ‖u q - u y‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u x - u p‖ - ‖u p - u q‖),
      sq_nonneg (‖u x - u p‖ - ‖u q - u y‖),
      sq_nonneg (‖u p - u q‖ - ‖u q - u y‖)]
  change ‖u x - u y‖ ^ 2 ≤ 3 * (b - a) *
    (cubeCoordinateEnergy u a b 0 x + cubeCoordinateEnergy u a b 1 p + cubeCoordinateEnergy u a b 2 q)
  nlinarith [h0, h1, h2]

end Spatial.Analysis
