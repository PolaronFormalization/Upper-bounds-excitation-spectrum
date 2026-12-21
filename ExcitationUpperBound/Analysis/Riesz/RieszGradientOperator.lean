import StrongCoupling.Spatial.Analysis.Fourier
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The actual all-L² Riesz gradient field. Its three bounded Fourier symbols
form an isometric map into the original L² product. This is a gradient-field
operator, not an assertion of an all-L²-to-L² Riesz value operator. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped InnerProductSpace ENNReal
namespace Spatial.Analysis

/-- The exact physical derivative symbol i k_j/|k|, totalized at zero. -/
def rieszGradientSymbol (j : Fin 3) (k : Spatial.EuclideanSpace3) : ℂ :=
  Complex.I * (k j : ℂ) * (‖k‖ : ℂ)⁻¹

lemma measurable_rieszGradientSymbol (j : Fin 3) : Measurable (rieszGradientSymbol j) := by
  have hc : Measurable (fun k : Spatial.EuclideanSpace3 => Complex.I * (k j : ℂ)) := by
    simpa only [Pi.mul_def, Function.comp_def] using
      (measurable_const (a := Complex.I)).mul
        (Complex.measurable_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).measurable)
  have hn : Measurable (fun k : Spatial.EuclideanSpace3 => (‖k‖ : ℂ)) := by
    simpa only [Function.comp_def] using Complex.measurable_ofReal.comp
      (measurable_norm : Measurable (fun k : Spatial.EuclideanSpace3 => ‖k‖))
  have hi : Measurable (fun k : Spatial.EuclideanSpace3 => (‖k‖ : ℂ)⁻¹) := hn.fun_inv
  change Measurable (fun k : Spatial.EuclideanSpace3 => Complex.I * (k j : ℂ) * (‖k‖ : ℂ)⁻¹)
  simpa only [Pi.mul_def] using hc.mul hi

lemma norm_rieszGradientSymbol_le_one (j : Fin 3) (k : Spatial.EuclideanSpace3) :
    ‖rieszGradientSymbol j k‖ ≤ 1 := by
  by_cases hk : k = 0
  · subst k
    simp [rieszGradientSymbol]
  have hc : |k j| ≤ ‖k‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k j
  change ‖Complex.I * (k j : ℂ) * (‖k‖ : ℂ)⁻¹‖ ≤ 1
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k)]
  exact (mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr (norm_nonneg k))).trans_eq
    (mul_inv_cancel₀ (norm_ne_zero_iff.mpr hk))

lemma sum_norm_sq_rieszGradientSymbol {k : Spatial.EuclideanSpace3} (hk : k ≠ 0) :
    (∑ j : Fin 3, ‖rieszGradientSymbol j k‖ ^ 2) = 1 := by
  have he (j : Fin 3) : ‖rieszGradientSymbol j k‖ ^ 2 = (k j) ^ 2 * (‖k‖⁻¹) ^ 2 := by
    simp only [rieszGradientSymbol, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_inv, abs_of_nonneg (norm_nonneg k), mul_pow, sq_abs]
  simp_rw [he]
  rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq, ← mul_pow,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hk), one_pow]

/-- Each actual bounded component is inverse Fourier, multiplication, then Fourier. -/
def rieszGradientComponent (j : Fin 3) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon := by
  let M : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
    boundedMultiplier (E := ℂ) (μ := (volume : Measure Spatial.EuclideanSpace3))
      (rieszGradientSymbol j) (measurable_rieszGradientSymbol j)
      (Eventually.of_forall (norm_rieszGradientSymbol_le_one j))
  exact (physicalFourierUnitary (H := ℂ)).symm.toLinearIsometry.toContinuousLinearMap.comp
    (M.comp (physicalFourierUnitary (H := ℂ)).toLinearIsometry.toContinuousLinearMap)

@[simp] lemma rieszGradientComponent_apply (j : Fin 3) (u : Spatial.OnePhonon) :
    rieszGradientComponent j u = (physicalFourierUnitary (H := ℂ)).symm
      (boundedMultiplier (E := ℂ) (μ := (volume : Measure Spatial.EuclideanSpace3))
        (rieszGradientSymbol j) (measurable_rieszGradientSymbol j)
        (Eventually.of_forall (norm_rieszGradientSymbol_le_one j))
        ((physicalFourierUnitary (H := ℂ)) u)) := rfl

/-- The original finite L² Hilbert product receives the three actual derivatives. -/
def rieszGradientOperator : Spatial.OnePhonon →L[ℂ]
    PiLp 2 (fun _ : Fin 3 => Spatial.OnePhonon) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => Spatial.OnePhonon)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi rieszGradientComponent)

@[simp] lemma rieszGradientOperator_apply (u : Spatial.OnePhonon) (j : Fin 3) :
    rieszGradientOperator u j = rieszGradientComponent j u := rfl

lemma physicalFourier_rieszGradientComponent_ae (j : Fin 3) (u : Spatial.OnePhonon) :
    physicalFourierUnitary (rieszGradientComponent j u) =ᵐ[volume]
      (fun k => rieszGradientSymbol j k * physicalFourierUnitary u k) := by
  rw [rieszGradientComponent_apply, LinearIsometryEquiv.apply_symm_apply]
  simpa only [smul_eq_mul] using
    (boundedMultiplier_ae (rieszGradientSymbol j) (measurable_rieszGradientSymbol j)
      (Eventually.of_forall (norm_rieszGradientSymbol_le_one j)) (physicalFourierUnitary u)).symm

/-- Exact energy preservation; the exceptional zero frequency is a null singleton. -/
theorem rieszGradientOperator_norm_sq (u : Spatial.OnePhonon) :
    ‖rieszGradientOperator u‖ ^ 2 = ‖u‖ ^ 2 := by
  have hmem (j : Fin 3) : MemLp
      (fun k => rieszGradientSymbol j k * physicalFourierUnitary u k) 2 volume :=
    (Lp.memLp (physicalFourierUnitary (rieszGradientComponent j u))).ae_eq
      (physicalFourier_rieszGradientComponent_ae j u)
  have hi (j : Fin 3) : Integrable
      (fun k => ‖rieszGradientSymbol j k * physicalFourierUnitary u k‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (hmem j).aestronglyMeasurable).mp (hmem j)
  have hn (j : Fin 3) : ‖rieszGradientComponent j u‖ ^ 2 =
      ∫ k, ‖rieszGradientSymbol j k * physicalFourierUnitary u k‖ ^ 2 := by
    rw [← (physicalFourierUnitary (H := ℂ)).norm_map (rieszGradientComponent j u), l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    exact (physicalFourier_rieszGradientComponent_ae j u).mono
      (fun k hk => congrArg (fun z : ℂ => ‖z‖ ^ 2) hk)
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ j : Fin 3, ‖rieszGradientComponent j u‖ ^ 2) = _
  simp_rw [hn]
  rw [← integral_finsetSum Finset.univ (fun j _ => hi j)]
  calc
    _ = ∫ k, ‖physicalFourierUnitary u k‖ ^ 2 := by
      apply integral_congr_ae
      have hzero : ∀ᵐ k : Spatial.EuclideanSpace3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hzero] with k hk
      simp only [norm_mul, mul_pow]
      rw [← Finset.sum_mul, sum_norm_sq_rieszGradientSymbol hk, one_mul]
    _ = ‖physicalFourierUnitary u‖ ^ 2 := (l2_norm_sq (𝕜 := ℂ) _).symm
    _ = _ := by rw [physicalFourierUnitary.norm_map]

theorem rieszGradientOperator_norm (u : Spatial.OnePhonon) :
    ‖rieszGradientOperator u‖ = ‖u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (rieszGradientOperator_norm_sq u)

/-- Isometric view of the same actual bounded gradient map. -/
def rieszGradientIsometry : Spatial.OnePhonon →ₗᵢ[ℂ]
    PiLp 2 (fun _ : Fin 3 => Spatial.OnePhonon) where
  toLinearMap := rieszGradientOperator.toLinearMap
  norm_map' := rieszGradientOperator_norm

end Spatial.Analysis
