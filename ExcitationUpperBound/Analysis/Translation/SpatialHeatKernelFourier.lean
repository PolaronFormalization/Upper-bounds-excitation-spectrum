import ExcitationUpperBound.Analysis.Translation.SpatialHeatKernel
import StrongCoupling.Spatial.Analysis.Fourier

/-! The pointwise physical Fourier integral in `lem:v5-lib-gaussian`.
The Gaussian endpoint is specialized to the actual E3 volume, with
`b = 1/(4t)`, linear coefficient `-I`, and vector `w = k`.
The source physical normalization is the existing `dilationAmplitude (2π)`.
Semigroup and time-integral identities remain separate obligations. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace Spatial.Analysis

private lemma spatialHeatKernel_gaussian_prefactor {t : ℝ} (ht : 0 < t) :
    (((4 * Real.pi * t) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
      ((Real.pi : ℂ) / ((1 / (4 * t) : ℝ) : ℂ)) ^
        (Module.finrank ℝ Spatial.EuclideanSpace3 / 2 : ℂ) = 1 := by
  have hA : 0 < 4 * Real.pi * t := mul_pos (mul_pos (by norm_num) Real.pi_pos) ht
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hdim : Module.finrank ℝ Spatial.EuclideanSpace3 = 3 := by
    simp [Spatial.EuclideanSpace3]
  have hb : (Real.pi : ℂ) / ((1 / (4 * t) : ℝ) : ℂ) =
      ((4 * Real.pi * t : ℝ) : ℂ) := by
    push_cast
    field_simp [htC]
  rw [hdim, hb]
  simp only [Nat.cast_ofNat]
  have hpow : (((4 * Real.pi * t) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) =
      ((4 * Real.pi * t : ℝ) : ℂ) ^ (3 / 2 : ℂ) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
      Complex.ofReal_cpow hA.le ((3 : ℝ) / 2)
  rw [← hpow, ← Complex.ofReal_mul, ← Real.rpow_add hA]
  norm_num

private lemma physicalPhase_mul_spatialHeatKernel (t : ℝ)
    (k x : Spatial.EuclideanSpace3) :
    physicalPhase k x * (spatialHeatKernel t x : ℂ) =
      (((4 * Real.pi * t) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-((1 / (4 * t) : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 +
          (-Complex.I) * (⟪k, x⟫_ℝ : ℂ)) := by
  unfold physicalPhase spatialHeatKernel
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  calc
    _ = (((4 * Real.pi * t) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
        (Complex.exp (((-⟪x, k⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((-‖x‖ ^ 2 / (4 * t) : ℝ) : ℂ)) := by ring
    _ = _ := by
      rw [← Complex.exp_add]
      congr 2
      rw [real_inner_comm x k]
      push_cast
      ring

/-- The ordinary complex phase integral has characteristic function `exp(-t|k|²)`. -/
theorem integral_physicalPhase_spatialHeatKernel {t : ℝ} (ht : 0 < t)
    (k : Spatial.EuclideanSpace3) :
    (∫ x : Spatial.EuclideanSpace3, physicalPhase k x * (spatialHeatKernel t x : ℂ)) =
      (Real.exp (-t * ‖k‖ ^ 2) : ℂ) := by
  have hb : 0 < ((1 / (4 * t) : ℝ) : ℂ).re := by
    change 0 < 1 / (4 * t)
    positivity
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hexponent : (-Complex.I) ^ 2 * (‖k‖ : ℂ) ^ 2 /
      (4 * ((1 / (4 * t) : ℝ) : ℂ)) = ((-t * ‖k‖ ^ 2 : ℝ) : ℂ) := by
    have hI : (-Complex.I) ^ 2 = (-1 : ℂ) := by norm_num
    rw [hI]
    push_cast
    field_simp [htC]
  calc
    (∫ x : Spatial.EuclideanSpace3, physicalPhase k x * (spatialHeatKernel t x : ℂ)) =
        (((4 * Real.pi * t) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          ∫ x : Spatial.EuclideanSpace3,
            Complex.exp (-((1 / (4 * t) : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 +
              (-Complex.I) * (⟪k, x⟫_ℝ : ℂ)) := by
      simp_rw [physicalPhase_mul_spatialHeatKernel]
      exact integral_const_mul _ _
    _ = _ := by
      rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb (-Complex.I) k,
        ← mul_assoc, spatialHeatKernel_gaussian_prefactor ht, one_mul, hexponent,
        ← Complex.ofReal_exp]

/-- Exactly the source physical Fourier convention and its `(2π)^(-3/2)` factor. -/
theorem physicalFourierIntegral_spatialHeatKernel {t : ℝ} (ht : 0 < t)
    (k : Spatial.EuclideanSpace3) :
    physicalFourierIntegral (fun x => (spatialHeatKernel t x : ℂ)) k =
      (dilationAmplitude (2 * Real.pi) : ℂ) * (Real.exp (-t * ‖k‖ ^ 2) : ℂ) := by
  unfold physicalFourierIntegral
  change (dilationAmplitude (2 * Real.pi) : ℂ) *
    (∫ x, physicalPhase k x * (spatialHeatKernel t x : ℂ)) = _
  rw [integral_physicalPhase_spatialHeatKernel ht]

end Spatial.Analysis
