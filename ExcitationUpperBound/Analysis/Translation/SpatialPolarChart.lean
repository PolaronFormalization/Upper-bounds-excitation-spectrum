import StrongCoupling.Spatial.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! The concrete three-dimensional polar chart in `lem:v5-lib-polar`.
The input coordinates are ordered `(r,u,θ)` on the existing Euclidean carrier.
This module supplies the local differential and its signed determinant; it
makes no integral change-of-variables claim. -/
noncomputable section
open Set Matrix
open scoped ContDiff

namespace Spatial.Analysis

/-- The exact open chart domain in radius, height fraction, and azimuth order. -/
def spatialPolarDomain : Set Spatial.EuclideanSpace3 :=
  {p | 0 < p 0 ∧ -1 < p 1 ∧ p 1 < 1 ∧ -Real.pi < p 2 ∧ p 2 < Real.pi}

lemma isOpen_spatialPolarDomain : IsOpen spatialPolarDomain := by
  change IsOpen ({p : Spatial.EuclideanSpace3 | 0 < p 0} ∩
    ({p : Spatial.EuclideanSpace3 | -1 < p 1} ∩
      ({p : Spatial.EuclideanSpace3 | p 1 < 1} ∩
        ({p : Spatial.EuclideanSpace3 | -Real.pi < p 2} ∩
          {p : Spatial.EuclideanSpace3 | p 2 < Real.pi}))))
  have hc (i : Fin 3) : Continuous (fun p : Spatial.EuclideanSpace3 => p i) :=
    (EuclideanSpace.proj i : Spatial.EuclideanSpace3 →L[ℝ] ℝ).continuous
  exact (isOpen_lt continuous_const (hc 0)).inter
    ((isOpen_lt continuous_const (hc 1)).inter
      ((isOpen_lt (hc 1) continuous_const).inter
        ((isOpen_lt continuous_const (hc 2)).inter
          (isOpen_lt (hc 2) continuous_const))))

lemma spatialPolar_sqrt_arg_pos {p : Spatial.EuclideanSpace3}
    (hp : p ∈ spatialPolarDomain) : 0 < 1 - (p 1) ^ 2 := by
  have hprod := mul_pos (sub_pos.mpr hp.2.2.1) (by linarith [hp.2.1] : 0 < 1 + p 1)
  nlinarith

/-- The chart takes values in the actual Euclidean `PiLp` carrier. -/
def spatialPolarChart (p : Spatial.EuclideanSpace3) : Spatial.EuclideanSpace3 :=
  WithLp.toLp 2 ![p 0 * Real.sqrt (1 - (p 1) ^ 2) * Real.cos (p 2),
    p 0 * Real.sqrt (1 - (p 1) ^ 2) * Real.sin (p 2), p 0 * p 1]

/-- Rows of the differential; its columns are the source's `(r,u,θ)` columns. -/
def spatialPolarMatrix (p : Spatial.EuclideanSpace3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let q := Real.sqrt (1 - (p 1) ^ 2)
  !![q * Real.cos (p 2), -(p 0) * p 1 * Real.cos (p 2) / q,
      -(p 0) * q * Real.sin (p 2);
    q * Real.sin (p 2), -(p 0) * p 1 * Real.sin (p 2) / q,
      p 0 * q * Real.cos (p 2);
    p 1, p 0, 0]

/-- The differential is a continuous linear map on that same Euclidean space. -/
def spatialPolarDerivative (p : Spatial.EuclideanSpace3) :
    Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3 :=
  (spatialPolarMatrix p).toEuclideanLin.toContinuousLinearMap

lemma spatialPolarDerivative_apply (p v : Spatial.EuclideanSpace3) (i : Fin 3) :
    spatialPolarDerivative p v i = ∑ j : Fin 3, spatialPolarMatrix p i j * v j := by
  simp [spatialPolarDerivative, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

lemma hasStrictFDerivAt_spatialPolarChart {p : Spatial.EuclideanSpace3}
    (hp : p ∈ spatialPolarDomain) :
    HasStrictFDerivAt spatialPolarChart (spatialPolarDerivative p) p := by
  have hcoord (i : Fin 3) : HasStrictFDerivAt
      (fun y : Spatial.EuclideanSpace3 => y i)
      (EuclideanSpace.proj i : Spatial.EuclideanSpace3 →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj i : Spatial.EuclideanSpace3 →L[ℝ] ℝ).hasStrictFDerivAt
  have harg := spatialPolar_sqrt_arg_pos hp
  have hqne : Real.sqrt (1 - (p 1) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr harg).ne'
  have hq := (((hcoord 1).pow 2).const_sub 1).sqrt harg.ne'
  have h0 := ((hcoord 0).mul hq).mul ((hcoord 2).cos)
  have h1 := ((hcoord 0).mul hq).mul ((hcoord 2).sin)
  have h2 := (hcoord 0).mul (hcoord 1)
  apply (hasStrictFDerivAt_piLp (p := 2)).mpr
  intro i
  fin_cases i
  · change HasStrictFDerivAt
      (fun y : Spatial.EuclideanSpace3 => y 0 * Real.sqrt (1 - (y 1) ^ 2) * Real.cos (y 2)) _ p
    refine h0.congr_fderiv ?_
    ext v
    simp [ContinuousLinearMap.comp_apply, spatialPolarDerivative_apply, spatialPolarMatrix,
      Fin.sum_univ_three, EuclideanSpace.proj, div_eq_mul_inv]
    <;> field_simp [hqne]
    <;> ring
  · change HasStrictFDerivAt
      (fun y : Spatial.EuclideanSpace3 => y 0 * Real.sqrt (1 - (y 1) ^ 2) * Real.sin (y 2)) _ p
    refine h1.congr_fderiv ?_
    ext v
    simp [ContinuousLinearMap.comp_apply, spatialPolarDerivative_apply, spatialPolarMatrix,
      Fin.sum_univ_three, EuclideanSpace.proj, div_eq_mul_inv]
    <;> field_simp [hqne]
    <;> ring
  · change HasStrictFDerivAt (fun y : Spatial.EuclideanSpace3 => y 0 * y 1) _ p
    refine h2.congr_fderiv ?_
    ext v
    simp [ContinuousLinearMap.comp_apply, spatialPolarDerivative_apply, spatialPolarMatrix,
      Fin.sum_univ_three, EuclideanSpace.proj]
    <;> ring

lemma hasFDerivAt_spatialPolarChart {p : Spatial.EuclideanSpace3}
    (hp : p ∈ spatialPolarDomain) :
    HasFDerivAt spatialPolarChart (spatialPolarDerivative p) p :=
  (hasStrictFDerivAt_spatialPolarChart hp).hasFDerivAt

lemma contDiffAt_spatialPolarChart {p : Spatial.EuclideanSpace3}
    (hp : p ∈ spatialPolarDomain) : ContDiffAt ℝ ∞ spatialPolarChart p := by
  have hc (i : Fin 3) : ContDiffAt ℝ ∞ (fun y : Spatial.EuclideanSpace3 => y i) p :=
    contDiffAt_piLp_apply 2
  have hq := (contDiffAt_const.sub ((hc 1).pow 2)).sqrt (spatialPolar_sqrt_arg_pos hp).ne'
  apply (contDiffAt_piLp (p := 2)).mpr
  intro i
  fin_cases i
  · exact ((hc 0).mul hq).mul (hc 2).cos
  · exact ((hc 0).mul hq).mul (hc 2).sin
  · exact (hc 0).mul (hc 1)

lemma contDiffOn_spatialPolarChart : ContDiffOn ℝ ∞ spatialPolarChart spatialPolarDomain :=
  fun _ hp => (contDiffAt_spatialPolarChart hp).contDiffWithinAt

/-- The radius column is `(q cos θ, q sin θ, u)`. -/
lemma spatialPolarDerivative_radius (p : Spatial.EuclideanSpace3) :
    spatialPolarDerivative p (EuclideanSpace.single 0 1) =
      WithLp.toLp 2 ![Real.sqrt (1 - (p 1) ^ 2) * Real.cos (p 2),
        Real.sqrt (1 - (p 1) ^ 2) * Real.sin (p 2), p 1] := by
  ext i
  fin_cases i <;> simp [spatialPolarDerivative_apply, spatialPolarMatrix]

/-- The height-fraction column is `r(-u cos θ/q, -u sin θ/q, 1)`. -/
lemma spatialPolarDerivative_height (p : Spatial.EuclideanSpace3) :
    spatialPolarDerivative p (EuclideanSpace.single 1 1) =
      p 0 • WithLp.toLp 2 ![-(p 1) * Real.cos (p 2) / Real.sqrt (1 - (p 1) ^ 2),
        -(p 1) * Real.sin (p 2) / Real.sqrt (1 - (p 1) ^ 2), (1 : ℝ)] := by
  ext i
  fin_cases i <;> simp [spatialPolarDerivative_apply, spatialPolarMatrix,
    div_eq_mul_inv] <;> ring

/-- The azimuth column is `r(-q sin θ, q cos θ, 0)`. -/
lemma spatialPolarDerivative_azimuth (p : Spatial.EuclideanSpace3) :
    spatialPolarDerivative p (EuclideanSpace.single 2 1) =
      p 0 • WithLp.toLp 2 ![-Real.sqrt (1 - (p 1) ^ 2) * Real.sin (p 2),
        Real.sqrt (1 - (p 1) ^ 2) * Real.cos (p 2), (0 : ℝ)] := by
  ext i
  fin_cases i <;> simp [spatialPolarDerivative_apply, spatialPolarMatrix] <;> ring

lemma det_spatialPolarMatrix {p : Spatial.EuclideanSpace3} (hp : p ∈ spatialPolarDomain) :
    (spatialPolarMatrix p).det = -(p 0) ^ 2 := by
  have harg := spatialPolar_sqrt_arg_pos hp
  have hqne : Real.sqrt (1 - (p 1) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr harg).ne'
  have he : (spatialPolarMatrix p).det =
      -(p 0) ^ 2 * ((Real.sqrt (1 - (p 1) ^ 2)) ^ 2 + (p 1) ^ 2) *
        ((Real.sin (p 2)) ^ 2 + (Real.cos (p 2)) ^ 2) := by
    rw [Matrix.det_fin_three]
    dsimp [spatialPolarMatrix]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hqne]
    <;> ring
  rw [he, Real.sq_sqrt harg.le, Real.sin_sq_add_cos_sq]
  ring

lemma det_spatialPolarDerivative {p : Spatial.EuclideanSpace3}
    (hp : p ∈ spatialPolarDomain) :
    LinearMap.det (spatialPolarDerivative p).toLinearMap = -(p 0) ^ 2 := by
  change LinearMap.det (spatialPolarMatrix p).toEuclideanLin = _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  exact det_spatialPolarMatrix hp

lemma abs_det_spatialPolarDerivative {p : Spatial.EuclideanSpace3}
    (hp : p ∈ spatialPolarDomain) :
    |LinearMap.det (spatialPolarDerivative p).toLinearMap| = (p 0) ^ 2 := by
  rw [det_spatialPolarDerivative hp, abs_neg, abs_of_nonneg (sq_nonneg _)]

lemma det_fderiv_spatialPolarChart {p : Spatial.EuclideanSpace3}
    (hp : p ∈ spatialPolarDomain) :
    LinearMap.det (fderiv ℝ spatialPolarChart p).toLinearMap = -(p 0) ^ 2 := by
  rw [(hasFDerivAt_spatialPolarChart hp).fderiv]
  exact det_spatialPolarDerivative hp

end Spatial.Analysis
