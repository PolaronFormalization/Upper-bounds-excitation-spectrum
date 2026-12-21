import ExcitationUpperBound.Analysis.Potential.YukawaKernel
import ExcitationUpperBound.Analysis.Translation.SpatialPolarIteratedIntegral
import StrongCoupling.Spatial.Analysis.Fourier
import StrongCoupling.Spatial.Analysis.PhaseDerivative
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Scalar exponential and actual polar-axis phase integrals for the Yukawa
Fourier calculation. Rotation to a general frequency and the final radial
Fourier identity are separate remaining obligations.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace Real

lemma integrableOn_exp_neg_mul_sin {b : ℝ} (hb : 0 < b) (c : ℝ) :
    IntegrableOn (fun r : ℝ => exp (-(b * r)) * sin (c * r)) (Ioi 0) volume := by
  let z : ℂ := -(b : ℂ) + (c : ℂ) * Complex.I
  have hz : z.re < 0 := by simpa [z] using neg_neg_of_pos hb
  have hi := (integrableOn_exp_mul_complex_Ioi hz 0).im
  apply hi.congr
  exact Eventually.of_forall (fun r => by simp [z, Complex.exp_im, neg_mul])

/-- The scalar sine integral in the source's Yukawa calculation, for all frequencies. -/
theorem integral_exp_neg_mul_sin {b : ℝ} (hb : 0 < b) (c : ℝ) :
    (∫ r in Ioi (0 : ℝ), exp (-(b * r)) * sin (c * r)) = c / (b ^ 2 + c ^ 2) := by
  let z : ℂ := -(b : ℂ) + (c : ℂ) * Complex.I
  have hz : z.re < 0 := by simpa [z] using neg_neg_of_pos hb
  have hi := integrableOn_exp_mul_complex_Ioi hz 0
  have he := integral_exp_mul_complex_Ioi hz 0
  calc
    _ = ∫ r in Ioi (0 : ℝ), (Complex.exp (z * (r : ℂ))).im := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun r => by simp [z, Complex.exp_im, neg_mul])
    _ = (∫ r in Ioi (0 : ℝ), Complex.exp (z * (r : ℂ))).im := integral_im hi
    _ = _ := by
      rw [he]
      simp [z, Complex.div_im, Complex.normSq_apply, pow_two]
      <;> ring

end Real

namespace Spatial.Analysis

/-- The height-fraction phase integral, including frequency zero through `sinc`. -/
theorem integral_polar_height_phase (c : ℝ) :
    (∫ u in (-1 : ℝ)..1, Complex.exp (((-c * u : ℝ) : ℂ) * Complex.I)) =
      ((2 * Real.sinc c : ℝ) : ℂ) := by
  by_cases hc : c = 0
  · subst c
    norm_num
  have hscale := intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
    (a := (-1 : ℝ)) (b := 1) (c := -c) (neg_ne_zero.mpr hc)
  simp only [mul_neg_one, neg_neg, mul_one] at hscale
  rw [intervalIntegral.integral_symm (a := -c) (b := c), integral_exp_mul_I_eq_sinc] at hscale
  calc
    _ = (-c)⁻¹ • (-(2 * (c : ℂ) * (Real.sinc c : ℂ))) := hscale
    _ = _ := by
      have hs : (-c)⁻¹ * (-(2 * c * Real.sinc c)) = 2 * Real.sinc c := by
        field_simp [hc]
        <;> ring
      have hcast : -(2 * (c : ℂ) * (Real.sinc c : ℂ)) =
          ((-(2 * c * Real.sinc c) : ℝ) : ℂ) := by norm_cast
      rw [hcast]
      calc
        _ = (((-c)⁻¹ * (-(2 * c * Real.sinc c)) : ℝ) : ℂ) :=
          (Complex.ofRealCLM.map_smul ((-c)⁻¹) (-(2 * c * Real.sinc c))).symm
        _ = _ := congrArg Complex.ofReal hs

theorem setIntegral_polar_height_phase (c : ℝ) :
    (∫ u in Ioo (-1 : ℝ) 1, Complex.exp (((-c * u : ℝ) : ℂ) * Complex.I)) =
      ((2 * Real.sinc c : ℝ) : ℂ) := by
  have h := integral_polar_height_phase c
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo] at h
  exact h

lemma physicalPhase_axis_spatialPolarPoint (ρ r u θ : ℝ) :
    physicalPhase (ρ • momentumAxis 2) (spatialPolarPoint r u θ) =
      Complex.exp (((-(r * ρ) * u : ℝ) : ℂ) * Complex.I) := by
  unfold physicalPhase
  rw [inner_smul_right, momentumAxis, EuclideanSpace.inner_single_right]
  have hz : spatialPolarPoint r u θ 2 = r * u := rfl
  simp only [mul_one, hz, starRingEnd_apply, star_trivial]
  congr 2
  push_cast
  ring

/-- The full two-angle phase integral on the actual spatial chart for an axial
frequency. Its constant is exactly `4π`, and frequency zero is included. -/
theorem integral_polar_axis_phase (ρ r : ℝ) :
    (∫ u in Ioo (-1 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi,
      physicalPhase (ρ • momentumAxis 2) (spatialPolarPoint r u θ)) =
        ((4 * Real.pi * Real.sinc (r * ρ) : ℝ) : ℂ) := by
  simp_rw [physicalPhase_axis_spatialPolarPoint]
  have hθ : (volume : Measure ℝ).real (Ioo (-Real.pi) Real.pi) = 2 * Real.pi := by
    change ((volume : Measure ℝ) (Ioo (-Real.pi) Real.pi)).toReal = _
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  simp_rw [setIntegral_const, hθ]
  rw [integral_smul, setIntegral_polar_height_phase]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp only [smul_eq_mul]
  push_cast
  ring_nf
  all_goals first
  | rfl
  | exact congrArg (fun z : ℂ => z * 4) (mul_comm _ _)

end Spatial.Analysis
