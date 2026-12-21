import ExcitationUpperBound.Analysis.Translation.SpatialPolarChart
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Radius and coordinate recovery, and injectivity of the actual Euclidean
polar chart from `lem:v5-lib-polar`. The global image characterization and
integral change of variables are separate obligations. -/
noncomputable section
open Set

namespace Spatial.Analysis

/-- The radius is recovered by the ordinary Euclidean norm on the chart domain. -/
lemma norm_spatialPolarChart {p : Spatial.EuclideanSpace3} (hp : p ∈ spatialPolarDomain) :
    ‖spatialPolarChart p‖ = p 0 := by
  have harg := spatialPolar_sqrt_arg_pos hp
  have he : ‖spatialPolarChart p‖ ^ 2 =
      (p 0) ^ 2 * ((Real.sqrt (1 - (p 1) ^ 2)) ^ 2 *
        ((Real.cos (p 2)) ^ 2 + (Real.sin (p 2)) ^ 2) + (p 1) ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    dsimp [spatialPolarChart]
    ring
  apply (sq_eq_sq₀ (norm_nonneg _) hp.1.le).mp
  rw [he, Real.cos_sq_add_sin_sq, Real.sq_sqrt harg.le]
  ring

lemma spatialPolarChart_eq_radius {p q : Spatial.EuclideanSpace3}
    (hp : p ∈ spatialPolarDomain) (hq : q ∈ spatialPolarDomain)
    (he : spatialPolarChart p = spatialPolarChart q) : p 0 = q 0 := by
  simpa only [norm_spatialPolarChart hp, norm_spatialPolarChart hq] using congrArg norm he

lemma spatialPolarChart_eq_height {p q : Spatial.EuclideanSpace3}
    (hp : p ∈ spatialPolarDomain) (hq : q ∈ spatialPolarDomain)
    (he : spatialPolarChart p = spatialPolarChart q) : p 1 = q 1 := by
  have hr := spatialPolarChart_eq_radius hp hq he
  have hz := congrArg (fun x : Spatial.EuclideanSpace3 => x 2) he
  change p 0 * p 1 = q 0 * q 1 at hz
  rw [← hr] at hz
  exact mul_left_cancel₀ hp.1.ne' hz

/-- Both trigonometric coordinates are recovered, not just one of them. -/
lemma spatialPolarChart_eq_cos_sin {p q : Spatial.EuclideanSpace3}
    (hp : p ∈ spatialPolarDomain) (hq : q ∈ spatialPolarDomain)
    (he : spatialPolarChart p = spatialPolarChart q) :
    Real.cos (p 2) = Real.cos (q 2) ∧ Real.sin (p 2) = Real.sin (q 2) := by
  have hr := spatialPolarChart_eq_radius hp hq he
  have hu := spatialPolarChart_eq_height hp hq he
  have hfactor : p 0 * Real.sqrt (1 - (p 1) ^ 2) ≠ 0 :=
    mul_ne_zero hp.1.ne' (Real.sqrt_pos.mpr (spatialPolar_sqrt_arg_pos hp)).ne'
  constructor
  · have hx := congrArg (fun x : Spatial.EuclideanSpace3 => x 0) he
    change p 0 * Real.sqrt (1 - (p 1) ^ 2) * Real.cos (p 2) =
      q 0 * Real.sqrt (1 - (q 1) ^ 2) * Real.cos (q 2) at hx
    rw [← hr, ← hu] at hx
    exact mul_left_cancel₀ hfactor hx
  · have hx := congrArg (fun x : Spatial.EuclideanSpace3 => x 1) he
    change p 0 * Real.sqrt (1 - (p 1) ^ 2) * Real.sin (p 2) =
      q 0 * Real.sqrt (1 - (q 1) ^ 2) * Real.sin (q 2) at hx
    rw [← hr, ← hu] at hx
    exact mul_left_cancel₀ hfactor hx

/-- Principal-argument uniqueness uses exactly the source azimuth interval. -/
lemma spatialPolarChart_eq_azimuth {p q : Spatial.EuclideanSpace3}
    (hp : p ∈ spatialPolarDomain) (hq : q ∈ spatialPolarDomain)
    (he : spatialPolarChart p = spatialPolarChart q) : p 2 = q 2 := by
  obtain ⟨hc, hs⟩ := spatialPolarChart_eq_cos_sin hp hq he
  have hz : (Real.cos (p 2) : ℂ) + (Real.sin (p 2) : ℂ) * Complex.I =
      (Real.cos (q 2) : ℂ) + (Real.sin (q 2) : ℂ) * Complex.I := by rw [hc, hs]
  have ha := congrArg Complex.arg hz
  simp only [Complex.ofReal_cos, Complex.ofReal_sin] at ha
  rw [Complex.arg_cos_add_sin_mul_I ⟨hp.2.2.2.1, hp.2.2.2.2.le⟩,
    Complex.arg_cos_add_sin_mul_I ⟨hq.2.2.2.1, hq.2.2.2.2.le⟩] at ha
  exact ha

/-- Injectivity holds on the exact open Euclidean chart domain. -/
theorem injOn_spatialPolarChart : Set.InjOn spatialPolarChart spatialPolarDomain := by
  intro p hp q hq he
  ext i
  fin_cases i
  · exact spatialPolarChart_eq_radius hp hq he
  · exact spatialPolarChart_eq_height hp hq he
  · exact spatialPolarChart_eq_azimuth hp hq he

end Spatial.Analysis
