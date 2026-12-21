import ExcitationUpperBound.Analysis.Potential.NewtonAngularIntegral
import ExcitationUpperBound.Analysis.Potential.CoulombPotentialPositivity
import ExcitationUpperBound.Analysis.Translation.SpatialAffineMeasure
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Newton's radial Coulomb integral on the actual E3 volume. The first
form uses `max r s`; splitting the two radial intervals and differentiating
are separate scalar steps. The origin and the Pekar coefficient are exact. -/
noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma weighted_newton_angular {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ρ : ℝ → ℝ) :
    (∫ u in Ioo (-1 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi,
      (s ^ 2 : ℝ) • ((‖r • momentumAxis 2 - spatialPolarPoint s u θ‖⁻¹ : ℂ) *
        (ρ ‖spatialPolarPoint s u θ‖ : ℂ))) =
      ((4 * Real.pi * ((s ^ 2 / max r s) * ρ s) : ℝ) : ℂ) := by
  calc
    _ = ∫ u in Ioo (-1 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi,
        ((s ^ 2 * (‖r • momentumAxis 2 - spatialPolarPoint s u θ‖⁻¹ * ρ s) : ℝ) : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      apply setIntegral_congr_fun measurableSet_Ioo
      intro θ hθ
      dsimp only
      rw [norm_spatialPolarPoint hs hu hθ]
      simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
    _ = ((∫ u in Ioo (-1 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi,
        s ^ 2 * (‖r • momentumAxis 2 - spatialPolarPoint s u θ‖⁻¹ * ρ s) : ℝ) : ℂ) := by
      simp only [integral_complex_ofReal]
    _ = _ := by
      congr 1
      have hinner (u : ℝ) :
          (∫ θ in Ioo (-Real.pi) Real.pi,
            s ^ 2 * (‖r • momentumAxis 2 - spatialPolarPoint s u θ‖⁻¹ * ρ s)) =
          (s ^ 2 * ρ s) * ∫ θ in Ioo (-Real.pi) Real.pi,
            ‖r • momentumAxis 2 - spatialPolarPoint s u θ‖⁻¹ := by
        simp_rw [show ∀ θ : ℝ, s ^ 2 *
          (‖r • momentumAxis 2 - spatialPolarPoint s u θ‖⁻¹ * ρ s) =
          (s ^ 2 * ρ s) * ‖r • momentumAxis 2 - spatialPolarPoint s u θ‖⁻¹ by
            intro θ; ring]
        exact integral_const_mul _ _
      simp_rw [hinner]
      rw [integral_const_mul, integral_newton_angular_kernel hr hs]
      ring

theorem coulombPotential_radial_axis (ρ : ℝ → ℝ)
    (h₁ : MemLp (fun y : Spatial.EuclideanSpace3 => ρ ‖y‖) 1 volume)
    (h₃ : MemLp (fun y : Spatial.EuclideanSpace3 => ρ ‖y‖) 3 volume)
    {r : ℝ} (hr : 0 < r) :
    coulombPotential (fun y => (ρ ‖y‖ : ℂ)) (r • momentumAxis 2) =
      ((4 * Real.pi * ∫ s in Ioi (0 : ℝ), (s ^ 2 / max r s) * ρ s : ℝ) : ℂ) := by
  let F : Spatial.EuclideanSpace3 → ℂ := fun y =>
    (‖r • momentumAxis 2 - y‖⁻¹ : ℂ) * (ρ ‖y‖ : ℂ)
  have hi : Integrable F (volume : Measure Spatial.EuclideanSpace3) :=
    integrable_coulombPotential (ρ := fun y : Spatial.EuclideanSpace3 => (ρ ‖y‖ : ℂ))
      h₁.ofReal h₃.ofReal (r • momentumAxis 2)
  unfold coulombPotential
  change (∫ y : Spatial.EuclideanSpace3, F y) = _
  calc
    _ = ∫ s in Ioi (0 : ℝ), ∫ u in Ioo (-1 : ℝ) 1,
        ∫ θ in Ioo (-Real.pi) Real.pi, (s ^ 2 : ℝ) • F (spatialPolarPoint s u θ) :=
      integral_spatialPolarChart_eq_iterated F hi
    _ = ∫ s in Ioi (0 : ℝ), ((4 * Real.pi * ((s ^ 2 / max r s) * ρ s) : ℝ) : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      exact weighted_newton_angular hr hs ρ
    _ = _ := by rw [integral_complex_ofReal, integral_const_mul]

lemma coulombPotential_radial_orthogonal (ρ : ℝ → ℝ)
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3)
    (x : Spatial.EuclideanSpace3) :
    coulombPotential (fun y => (ρ ‖y‖ : ℂ)) (U x) =
      coulombPotential (fun y => (ρ ‖y‖ : ℂ)) x := by
  unfold coulombPotential
  have he := (measurePreserving_spatialOrthogonal U).integral_comp
    U.toHomeomorph.measurableEmbedding
    (fun y : Spatial.EuclideanSpace3 => (‖U x - y‖⁻¹ : ℂ) * (ρ ‖y‖ : ℂ))
  calc
    _ = ∫ y : Spatial.EuclideanSpace3, (‖U x - U y‖⁻¹ : ℂ) * (ρ ‖U y‖ : ℂ) := he.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [← U.map_sub, U.norm_map, U.norm_map]

/-- The exact Newton integral before the scalar split at the observation radius. -/
theorem coulombPotential_radial_newton (ρ : ℝ → ℝ)
    (h₁ : MemLp (fun y : Spatial.EuclideanSpace3 => ρ ‖y‖) 1 volume)
    (h₃ : MemLp (fun y : Spatial.EuclideanSpace3 => ρ ‖y‖) 3 volume)
    (x : Spatial.EuclideanSpace3) (hx : x ≠ 0) :
    coulombPotential (fun y => (ρ ‖y‖ : ℂ)) x =
      ((4 * Real.pi * ∫ s in Ioi (0 : ℝ), (s ^ 2 / max ‖x‖ s) * ρ s : ℝ) : ℂ) := by
  have hn : ‖x‖ = ‖‖x‖ • momentumAxis 2‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), momentumAxis_norm, mul_one]
  let U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3 :=
    (ℝ ∙ (x - ‖x‖ • momentumAxis 2))ᗮ.reflection
  have haxis : U x = ‖x‖ • momentumAxis 2 := Submodule.reflection_sub hn
  have he := coulombPotential_radial_orthogonal ρ U x
  rw [haxis] at he
  rw [← he]
  exact coulombPotential_radial_axis ρ h₁ h₃ (norm_pos_iff.mpr hx)

theorem coulombPotential_radial_zero (ρ : ℝ → ℝ)
    (h₁ : MemLp (fun y : Spatial.EuclideanSpace3 => ρ ‖y‖) 1 volume)
    (h₃ : MemLp (fun y : Spatial.EuclideanSpace3 => ρ ‖y‖) 3 volume) :
    coulombPotential (fun y => (ρ ‖y‖ : ℂ)) 0 =
      ((4 * Real.pi * ∫ s in Ioi (0 : ℝ), s * ρ s : ℝ) : ℂ) := by
  have hi : Integrable (fun y : Spatial.EuclideanSpace3 =>
      (‖(0 : Spatial.EuclideanSpace3) - y‖⁻¹ : ℂ) * (ρ ‖y‖ : ℂ))
      (volume : Measure Spatial.EuclideanSpace3) :=
    integrable_coulombPotential (ρ := fun y : Spatial.EuclideanSpace3 => (ρ ‖y‖ : ℂ))
      h₁.ofReal h₃.ofReal 0
  have hF : Integrable (fun y : Spatial.EuclideanSpace3 =>
      ((‖y‖⁻¹ * ρ ‖y‖ : ℝ) : ℂ)) volume := by
    refine hi.congr (Eventually.of_forall ?_)
    intro y
    simp only [zero_sub, norm_neg, Complex.ofReal_mul, Complex.ofReal_inv]
  have he : (∫ s in Ioi (0 : ℝ), (s ^ 2 : ℝ) • ((s⁻¹ * ρ s : ℝ) : ℂ)) =
      ∫ s in Ioi (0 : ℝ), ((s * ρ s : ℝ) : ℂ) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    rw [Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    field_simp [hs0.ne']
    <;> ring
  calc
    _ = ∫ y : Spatial.EuclideanSpace3, ((‖y‖⁻¹ * ρ ‖y‖ : ℝ) : ℂ) := by
      unfold coulombPotential
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [zero_sub, norm_neg, Complex.ofReal_mul, Complex.ofReal_inv]
    _ = (4 * Real.pi : ℝ) •
        ∫ s in Ioi (0 : ℝ), (s ^ 2 : ℝ) • ((s⁻¹ * ρ s : ℝ) : ℂ) :=
      integral_radial_spatial (fun s => ((s⁻¹ * ρ s : ℝ) : ℂ)) hF
    _ = _ := by rw [he, integral_complex_ofReal, Complex.real_smul, ← Complex.ofReal_mul]

/-- The source's Euler potential has coefficient `1/(2π)`, so its
Newton coefficient is exactly `2`, not `4π`. -/
theorem pekar_scaled_coulombPotential_radial_newton (ρ : ℝ → ℝ)
    (h₁ : MemLp (fun y : Spatial.EuclideanSpace3 => ρ ‖y‖) 1 volume)
    (h₃ : MemLp (fun y : Spatial.EuclideanSpace3 => ρ ‖y‖) 3 volume)
    (x : Spatial.EuclideanSpace3) (hx : x ≠ 0) :
    (1 / (2 * Real.pi) : ℂ) * coulombPotential (fun y => (ρ ‖y‖ : ℂ)) x =
      ((2 * ∫ s in Ioi (0 : ℝ), (s ^ 2 / max ‖x‖ s) * ρ s : ℝ) : ℂ) := by
  rw [coulombPotential_radial_newton ρ h₁ h₃ x hx]
  have hpref : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hpref, ← Complex.ofReal_mul]
  congr 1
  field_simp [Real.pi_ne_zero]
  <;> ring

end Spatial.Analysis
