import ExcitationUpperBound.Analysis.Translation.SpatialPolarInjectivity

/-! The global image of the actual Euclidean polar chart in `lem:v5-lib-polar`.
Its explicit inverse uses the principal complex argument away from the excluded
half-plane. No global inverse or integral substitution theorem is assumed. -/
noncomputable section
open Set

namespace Spatial.Analysis

/-- The source's excluded half-plane, including the vertical axis. -/
def spatialPolarCut : Set Spatial.EuclideanSpace3 := {x | x 1 = 0 ∧ x 0 ≤ 0}

/-- The first two spatial coordinates, regarded as one actual complex number. -/
def spatialHorizontalComplex (x : Spatial.EuclideanSpace3) : ℂ :=
  (x 0 : ℂ) + (x 1 : ℂ) * Complex.I

@[simp] lemma spatialHorizontalComplex_re (x : Spatial.EuclideanSpace3) :
    (spatialHorizontalComplex x).re = x 0 := by simp [spatialHorizontalComplex]
@[simp] lemma spatialHorizontalComplex_im (x : Spatial.EuclideanSpace3) :
    (spatialHorizontalComplex x).im = x 1 := by simp [spatialHorizontalComplex]

lemma spatialHorizontalComplex_ne_zero {x : Spatial.EuclideanSpace3}
    (hx : x ∉ spatialPolarCut) : spatialHorizontalComplex x ≠ 0 := by
  intro hz
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [spatialHorizontalComplex_re, spatialHorizontalComplex_im,
    Complex.zero_re, Complex.zero_im] at hre him
  exact hx ⟨him, hre.le⟩

lemma norm_sq_spatialHorizontalComplex (x : Spatial.EuclideanSpace3) :
    ‖x‖ ^ 2 = ‖spatialHorizontalComplex x‖ ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm,
    Complex.normSq_apply, spatialHorizontalComplex_re, spatialHorizontalComplex_im]
  ring

lemma norm_pos_of_not_mem_spatialPolarCut {x : Spatial.EuclideanSpace3}
    (hx : x ∉ spatialPolarCut) : 0 < ‖x‖ := by
  have hz := norm_pos_iff.mpr (spatialHorizontalComplex_ne_zero hx)
  have he := norm_sq_spatialHorizontalComplex x
  nlinarith [sq_pos_of_pos hz, sq_nonneg (x 2), norm_nonneg x]

lemma abs_height_lt_norm_of_not_mem_spatialPolarCut {x : Spatial.EuclideanSpace3}
    (hx : x ∉ spatialPolarCut) : |x 2| < ‖x‖ := by
  have hz := norm_pos_iff.mpr (spatialHorizontalComplex_ne_zero hx)
  have he := norm_sq_spatialHorizontalComplex x
  apply (sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs]
  nlinarith [sq_pos_of_pos hz]

/-- Radius, normalized height, and principal azimuth, on the existing E3 carrier. -/
def spatialPolarInverse (x : Spatial.EuclideanSpace3) : Spatial.EuclideanSpace3 :=
  WithLp.toLp 2 ![‖x‖, x 2 / ‖x‖, Complex.arg (spatialHorizontalComplex x)]

lemma spatialPolarInverse_mem_domain {x : Spatial.EuclideanSpace3}
    (hx : x ∉ spatialPolarCut) : spatialPolarInverse x ∈ spatialPolarDomain := by
  have hr := norm_pos_of_not_mem_spatialPolarCut hx
  have hu : |x 2 / ‖x‖| < 1 := by
    rw [abs_div, abs_of_nonneg (norm_nonneg x)]
    exact (div_lt_one hr).mpr (abs_height_lt_norm_of_not_mem_spatialPolarCut hx)
  change 0 < ‖x‖ ∧ -1 < x 2 / ‖x‖ ∧ x 2 / ‖x‖ < 1 ∧
    -Real.pi < Complex.arg (spatialHorizontalComplex x) ∧
      Complex.arg (spatialHorizontalComplex x) < Real.pi
  refine ⟨hr, (abs_lt.mp hu).1, (abs_lt.mp hu).2, Complex.neg_pi_lt_arg _, ?_⟩
  apply Complex.arg_lt_pi_iff.mpr
  by_cases him : x 1 = 0
  · left
    have hre : 0 < x 0 := lt_of_not_ge (fun hle => hx ⟨him, hle⟩)
    simpa only [spatialHorizontalComplex_re] using hre.le
  · right
    simpa only [spatialHorizontalComplex_im] using him

/-- The horizontal norm is the radius times the source square-root factor. -/
lemma spatialPolar_radial_factor {x : Spatial.EuclideanSpace3}
    (hx : x ∉ spatialPolarCut) :
    ‖x‖ * Real.sqrt (1 - (x 2 / ‖x‖) ^ 2) = ‖spatialHorizontalComplex x‖ := by
  have hr := norm_pos_of_not_mem_spatialPolarCut hx
  have harg := spatialPolar_sqrt_arg_pos (spatialPolarInverse_mem_domain hx)
  change 0 < 1 - (x 2 / ‖x‖) ^ 2 at harg
  have he := norm_sq_spatialHorizontalComplex x
  have hroot : ‖spatialHorizontalComplex x‖ / ‖x‖ =
      Real.sqrt (1 - (x 2 / ‖x‖) ^ 2) := by
    apply (sq_eq_sq₀ (div_nonneg (norm_nonneg _) hr.le) (Real.sqrt_nonneg _)).mp
    rw [div_pow, Real.sq_sqrt harg.le, div_pow]
    field_simp [hr.ne']
    nlinarith [he]
  rw [← hroot]
  field_simp [hr.ne']
  <;> ring

/-- The proposed inverse reconstructs every point outside the excluded half-plane. -/
lemma spatialPolarChart_inverse {x : Spatial.EuclideanSpace3}
    (hx : x ∉ spatialPolarCut) : spatialPolarChart (spatialPolarInverse x) = x := by
  have hz := spatialHorizontalComplex_ne_zero hx
  have hnz := norm_ne_zero_iff.mpr hz
  have hr := (norm_pos_of_not_mem_spatialPolarCut hx).ne'
  have hf := spatialPolar_radial_factor hx
  ext i
  fin_cases i
  · change ‖x‖ * Real.sqrt (1 - (x 2 / ‖x‖) ^ 2) *
      Real.cos (Complex.arg (spatialHorizontalComplex x)) = x 0
    rw [hf, Complex.cos_arg hz, spatialHorizontalComplex_re]
    field_simp [hnz]
    <;> ring
  · change ‖x‖ * Real.sqrt (1 - (x 2 / ‖x‖) ^ 2) *
      Real.sin (Complex.arg (spatialHorizontalComplex x)) = x 1
    rw [hf, Complex.sin_arg, spatialHorizontalComplex_im]
    field_simp [hnz]
    <;> ring
  · change ‖x‖ * (x 2 / ‖x‖) = x 2
    field_simp [hr]
    <;> ring

lemma spatialPolarChart_not_mem_cut {p : Spatial.EuclideanSpace3}
    (hp : p ∈ spatialPolarDomain) : spatialPolarChart p ∉ spatialPolarCut := by
  intro hcut
  have hfactor : 0 < p 0 * Real.sqrt (1 - (p 1) ^ 2) :=
    mul_pos hp.1 (Real.sqrt_pos.mpr (spatialPolar_sqrt_arg_pos hp))
  have hy : p 0 * Real.sqrt (1 - (p 1) ^ 2) * Real.sin (p 2) = 0 := hcut.1
  have hs : Real.sin (p 2) = 0 := (mul_eq_zero.mp hy).resolve_left hfactor.ne'
  have htheta : p 2 = 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt hp.2.2.2.1 hp.2.2.2.2).mp hs
  have hpos : 0 < spatialPolarChart p 0 := by
    change 0 < p 0 * Real.sqrt (1 - (p 1) ^ 2) * Real.cos (p 2)
    rw [htheta, Real.cos_zero, mul_one]
    exact hfactor
  exact (not_le_of_gt hpos) hcut.2

/-- Exactly the source image: the complement of `x₁ = 0, x₀ ≤ 0`. -/
theorem image_spatialPolarChart :
    spatialPolarChart '' spatialPolarDomain = spatialPolarCutᶜ := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact spatialPolarChart_not_mem_cut hp
  · intro hx
    exact ⟨spatialPolarInverse x, spatialPolarInverse_mem_domain hx,
      spatialPolarChart_inverse hx⟩

lemma spatialPolarInverse_chart {p : Spatial.EuclideanSpace3}
    (hp : p ∈ spatialPolarDomain) : spatialPolarInverse (spatialPolarChart p) = p := by
  apply injOn_spatialPolarChart
    (spatialPolarInverse_mem_domain (spatialPolarChart_not_mem_cut hp)) hp
  exact spatialPolarChart_inverse (spatialPolarChart_not_mem_cut hp)

end Spatial.Analysis
