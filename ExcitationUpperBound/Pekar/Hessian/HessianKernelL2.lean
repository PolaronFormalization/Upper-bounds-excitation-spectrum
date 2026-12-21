import ExcitationUpperBound.Pekar.Hessian.HessianKernelTonelli
import ExcitationUpperBound.Analysis.MeasurableKernelSections
import StrongCoupling.Spatial.Analysis.Fourier

/-! The genuine L² momentum kernel, obtained through nonnegative Tonelli
rather than the unchecked Bochner energy drafts. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

/-- The source physical momentum kernel, with A=(2π)^(-3/2). -/
def hessianMomentumKernel (ψ : Spatial.OnePhonon) (z : E × E) : ℂ :=
  (dilationAmplitude (2 * Real.pi) / Real.sqrt (1 + ‖z.1‖ ^ 2) / ‖z.2‖ : ℝ) •
    physicalFourierUnitary (H := ℂ) ψ (z.1 - z.2)

lemma hessianMomentumKernel_apply (ψ : Spatial.OnePhonon) (p q : E) :
    hessianMomentumKernel ψ (p, q) =
      (dilationAmplitude (2 * Real.pi) : ℂ) * physicalFourierUnitary (H := ℂ) ψ (p - q) /
        ((Real.sqrt (1 + ‖p‖ ^ 2) : ℂ) * (‖q‖ : ℂ)) := by
  simp only [hessianMomentumKernel, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv, mul_inv]
  ring

lemma hessianMomentumKernel_stronglyMeasurable (ψ : Spatial.OnePhonon) :
    StronglyMeasurable (hessianMomentumKernel ψ) := by
  have hc : Measurable (fun z : E × E =>
      dilationAmplitude (2 * Real.pi) / Real.sqrt (1 + ‖z.1‖ ^ 2) / ‖z.2‖) := by fun_prop
  have hF : StronglyMeasurable (fun z : E × E =>
      physicalFourierUnitary (H := ℂ) ψ (z.1 - z.2)) := by
    simpa only [Function.comp_def, Pi.sub_apply] using
      (Lp.stronglyMeasurable (physicalFourierUnitary (H := ℂ) ψ)).comp_measurable
        (measurable_fst.sub measurable_snd)
  change StronglyMeasurable ((fun z : E × E =>
    dilationAmplitude (2 * Real.pi) / Real.sqrt (1 + ‖z.1‖ ^ 2) / ‖z.2‖) •
      (fun z : E × E => physicalFourierUnitary (H := ℂ) ψ (z.1 - z.2)))
  exact hc.stronglyMeasurable.smul hF

lemma hessianMomentumKernel_norm_sq (ψ : Spatial.OnePhonon) (z : E × E) :
    ‖hessianMomentumKernel ψ z‖ ^ 2 = dilationAmplitude (2 * Real.pi) ^ 2 *
      (‖physicalFourierUnitary (H := ℂ) ψ (z.1 - z.2)‖ ^ 2 *
        (1 / ((1 + ‖z.1‖ ^ 2) * ‖z.2‖ ^ 2))) := by
  simp only [hessianMomentumKernel, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow]
  rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖z.1‖ ^ 2)]
  simp only [div_eq_mul_inv, one_div, mul_inv]
  ring

/-- Product-space L² membership is derived from the actual finite Tonelli
bound. No global L¹ assumption on a kernel-input product is used. -/
theorem hessianMomentumKernel_memLp (ψ : Spatial.OnePhonon) :
    MemLp (hessianMomentumKernel ψ) 2
      ((volume : Measure E).prod (volume : Measure E)) := by
  obtain ⟨C, hC, hb⟩ := exists_hessianKernel_lintegral_bound
  let F := physicalFourierUnitary (H := ℂ) ψ
  let f : E → ℝ≥0∞ := fun x => ENNReal.ofReal (‖F x‖ ^ 2)
  let A : ℝ := dilationAmplitude (2 * Real.pi)
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp ((Lp.stronglyMeasurable F).measurable.norm.pow_const 2)
  have hF2 : Integrable (fun x : E => ‖F x‖ ^ 2) (volume : Measure E) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  have hfinite : (∫⁻ x : E, f x) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x : E => sq_nonneg ‖F x‖))).mp
      hF2.hasFiniteIntegral
  have heq (z : E × E) : ENNReal.ofReal (‖hessianMomentumKernel ψ z‖ ^ 2) =
      ENNReal.ofReal (A ^ 2) * (f (z.1 - z.2) *
        ENNReal.ofReal (1 / ((1 + ‖z.1‖ ^ 2) * ‖z.2‖ ^ 2))) := by
    rw [hessianMomentumKernel_norm_sq, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_mul (sq_nonneg _)]
  have hlin : (∫⁻ z : E × E, ENNReal.ofReal (‖hessianMomentumKernel ψ z‖ ^ 2)
      ∂((volume : Measure E).prod (volume : Measure E))) = ENNReal.ofReal (A ^ 2) *
        ∫⁻ z : E × E, f (z.1 - z.2) *
          ENNReal.ofReal (1 / ((1 + ‖z.1‖ ^ 2) * ‖z.2‖ ^ 2))
          ∂((volume : Measure E).prod (volume : Measure E)) := by
    simp_rw [heq]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hbound := mul_le_mul' (le_refl (ENNReal.ofReal (A ^ 2))) (hb f hf)
  have htop : ENNReal.ofReal (A ^ 2) * (ENNReal.ofReal C * ∫⁻ x : E, f x) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite)
  have hsq : Integrable (fun z : E × E => ‖hessianMomentumKernel ψ z‖ ^ 2)
      ((volume : Measure E).prod (volume : Measure E)) :=
    ⟨((hessianMomentumKernel_stronglyMeasurable ψ).norm.pow 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
        (fun z : E × E => sq_nonneg ‖hessianMomentumKernel ψ z‖))).mpr
          ((hlin.trans_le hbound).trans_lt htop)⟩
  exact (memLp_two_iff_integrable_sq_norm
    (hessianMomentumKernel_stronglyMeasurable ψ).aestronglyMeasurable).mpr hsq

def hessianMomentumKernelClass (ψ : Spatial.OnePhonon) :
    Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E)) :=
  (hessianMomentumKernel_memLp ψ).toLp (hessianMomentumKernel ψ)

lemma hessianMomentumKernelClass_ae (ψ : Spatial.OnePhonon) :
    hessianMomentumKernelClass ψ =ᵐ[(volume : Measure E).prod (volume : Measure E)] hessianMomentumKernel ψ :=
  (hessianMomentumKernel_memLp ψ).coeFn_toLp

def hessianMomentumKernelOperator (ψ : Spatial.OnePhonon) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  kernelSectionOperator (hessianMomentumKernelClass ψ)

end Spatial.Analysis
