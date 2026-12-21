import ExcitationUpperBound.Pekar.Hessian.HessianAnnularKernelDomain
import ExcitationUpperBound.Pekar.Hessian.HessianAnnularKernelProduct

/-! Exact literal Fourier-kernel action on the proved annular domain.
The numerator uses the ordinary Fourier integral of the original L¹ function. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

/-- The literal physical momentum kernel applied to the actual Fourier input. -/
def hessianAnnularKernelIntegrand (ψ : E → ℂ) (η : Spatial.OnePhonon) (p q : E) : ℂ :=
  ((dilationAmplitude (2 * Real.pi) : ℂ) * physicalFourierIntegral ψ (p - q) /
    ((Real.sqrt (1 + ‖p‖ ^ 2) : ℂ) * (‖q‖ : ℂ))) *
      physicalFourierUnitary (H := ℂ) η q

private lemma annular_integrand_factor (ψ : E → ℂ) (η : Spatial.OnePhonon) (p q : E) :
    hessianAnnularKernelIntegrand ψ η p q =
      (((Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ : ℝ) : ℂ) *
        ((dilationAmplitude (2 * Real.pi) : ℂ) *
          (physicalFourierIntegral ψ (p - q) * hessianRieszInverseSymbol η q)) := by
  simp only [hessianAnnularKernelIntegrand, hessianRieszInverseSymbol,
    Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_inv]
  ring

/-- Both sides of the annular kernel formula are genuine ordinary integrals,
with exactly the original coefficient A=(2π)^(-3/2). -/
theorem hessian_annular_kernel_action (ψ : E → ℂ)
    (hψ : Integrable ψ (volume : Measure E)) (η : Spatial.OnePhonon)
    (φ : CompactSchwartzTest) (δ : ℝ) (hδ : 0 < δ)
    (hφ : ∀ k : E, ‖k‖ < δ → φ.val k = 0)
    (hF : physicalFourierUnitary (H := ℂ) η =ᵐ[volume] (φ.val : E → ℂ)) (p : E) :
    Integrable (fun x : E => ψ x * rieszSobolevOperator η x) (volume : Measure E) ∧
    Integrable (hessianAnnularKernelIntegrand ψ η p) (volume : Measure E) ∧
    ((Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ : ℝ) •
      physicalFourierIntegral (fun x : E => ψ x * rieszSobolevOperator η x) p =
        ∫ q : E, hessianAnnularKernelIntegrand ψ η p q := by
  let g := hessianRieszInverseSymbol η
  have hg : Integrable g (volume : Measure E) :=
    integrable_hessianRieszInverseSymbol_of_annular η φ δ hδ hφ hF
  have hrep := rieszSobolevOperator_annular_ae η φ δ hδ hφ hF
  have hprod : (fun x : E => ψ x * rieszSobolevOperator η x) =ᵐ[volume]
      (fun x => ψ x * physicalFourierInvIntegral g x) := by
    filter_upwards [hrep] with x hx
    exact congrArg (fun z : ℂ => ψ x * z) hx
  have hactual : Integrable (fun x : E => ψ x * rieszSobolevOperator η x) (volume : Measure E) :=
    (integrable_mul_physicalFourierInvIntegral ψ g hψ hg).congr hprod.symm
  have hbase : Integrable (fun q : E => physicalFourierIntegral ψ (p - q) * g q)
      (volume : Measure E) := by
    have hcont : Continuous (fun q : E => physicalFourierIntegral ψ (p - q)) :=
      (physicalFourierIntegral_continuous ψ hψ).comp (continuous_const.sub continuous_id)
    apply hg.bdd_mul hcont.aestronglyMeasurable
    exact Eventually.of_forall (fun q => physicalFourierIntegral_norm_bound ψ hψ (p - q))
  have hkernel : Integrable (hessianAnnularKernelIntegrand ψ η p) (volume : Measure E) := by
    apply ((hbase.const_mul (dilationAmplitude (2 * Real.pi) : ℂ)).const_mul
      (((Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ : ℝ) : ℂ)).congr
    exact Eventually.of_forall (fun q => (annular_integrand_factor ψ η p q).symm)
  refine ⟨hactual, hkernel, ?_⟩
  have heq : physicalFourierIntegral (fun x : E => ψ x * rieszSobolevOperator η x) p =
      physicalFourierIntegral (fun x => ψ x * physicalFourierInvIntegral g x) p := by
    unfold physicalFourierIntegral
    apply congrArg (fun z : ℂ => (dilationAmplitude (2 * Real.pi) : ℂ) • z)
    apply integral_congr_ae
    filter_upwards [hprod] with x hx
    exact congrArg (fun z : ℂ => physicalPhase p x • z) hx
  rw [heq, physicalFourierIntegral_mul_inverseIntegral ψ g hψ hg p, Complex.real_smul]
  simp_rw [annular_integrand_factor]
  rw [integral_const_mul, integral_const_mul]

end Spatial.Analysis
