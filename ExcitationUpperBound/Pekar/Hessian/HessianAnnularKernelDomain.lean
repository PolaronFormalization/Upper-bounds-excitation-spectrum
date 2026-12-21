import ExcitationUpperBound.Pekar.Hessian.HessianFourierKernelRieszDomain
import StrongCoupling.Spatial.Analysis.PhysicalFourierRepresentation

/-! Ordinary inverse Fourier representatives of I₁ on the actual annular
compact Fourier domain. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

/-- The annular cutoff controls the genuine inverse-radius symbol in L¹. -/
theorem integrable_hessianRieszInverseSymbol_of_annular (η : Spatial.OnePhonon)
    (φ : CompactSchwartzTest) (δ : ℝ) (hδ : 0 < δ)
    (hφ : ∀ k : E, ‖k‖ < δ → φ.val k = 0)
    (hF : physicalFourierUnitary (H := ℂ) η =ᵐ[volume] (φ.val : E → ℂ)) :
    Integrable (hessianRieszInverseSymbol η) (volume : Measure E) := by
  have hm : AEStronglyMeasurable (hessianRieszInverseSymbol η) (volume : Measure E) := by
    change AEStronglyMeasurable (fun k : E =>
      (‖k‖⁻¹ : ℝ) • physicalFourierUnitary (H := ℂ) η k) (volume : Measure E)
    exact measurable_norm.fun_inv.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable (physicalFourierUnitary (H := ℂ) η))
  have hmajor : MemLp (fun k : E => δ⁻¹ * ‖φ.val k‖) 1 (volume : Measure E) :=
    (φ.val.memLp 1).norm.const_mul _
  apply memLp_one_iff_integrable.mp
  apply hmajor.of_le hm
  filter_upwards [hF] with k hk
  change ‖(‖k‖⁻¹ : ℝ) • physicalFourierUnitary (H := ℂ) η k‖ ≤ ‖δ⁻¹ * ‖φ.val k‖‖
  rw [hk, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg _)),
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg k))]
  by_cases hsmall : ‖k‖ < δ
  · rw [hφ k hsmall, norm_zero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (le_of_not_gt hsmall)) (norm_nonneg _)

/-- The actual L²→L⁶ extension has the ordinary inverse-integral representative
on annular compact Fourier tests. -/
theorem rieszSobolevOperator_annular_ae (η : Spatial.OnePhonon)
    (φ : CompactSchwartzTest) (δ : ℝ) (hδ : 0 < δ)
    (hφ : ∀ k : E, ‖k‖ < δ → φ.val k = 0)
    (hF : physicalFourierUnitary (H := ℂ) η =ᵐ[volume] (φ.val : E → ℂ)) :
    rieszSobolevOperator η =ᵐ[volume] physicalFourierInvIntegral (hessianRieszInverseSymbol η) := by
  let h2 := hessianRieszInverseSymbol_memLp_of_annular η φ δ hδ hφ hF
  have h1 := integrable_hessianRieszInverseSymbol_of_annular η φ δ hδ hφ hF
  rw [rieszSobolevOperator_eq_admissible η h2]
  have hv := sobolevToLpSix_ae (hessianRieszAdmissibleSobolev η h2)
  rw [hessianRieszAdmissibleSobolev_zero] at hv
  exact hv.trans (physicalFourierInvIntegral_compat (hessianRieszInverseSymbol η) h1 h2).symm

end Spatial.Analysis
