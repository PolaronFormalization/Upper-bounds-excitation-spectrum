import ExcitationUpperBound.Pekar.Hessian.HessianKernelOperatorIdentity
import ExcitationUpperBound.Pekar.Hessian.HessianKernelTraceSummability

/-! Actual spatial-factor column bounds transported through the physical
Fourier unitary from the proved square-integrable momentum kernel. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

private lemma norm_hessianSpatialFactor_eq_kernel (ψ : E → ℂ)
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E))
    (h3 : MemLp ψ 3 (volume : Measure E)) (f : Spatial.OnePhonon) :
    ‖hessianSpatialFactor ψ h3 f‖ =
      ‖hessianMomentumKernelOperator (h2.toLp ψ) (physicalFourierUnitary (H := ℂ) f)‖ := by
  rw [← physicalFourier_hessianSpatialFactor_eq_kernel ψ h1 h2 h3 f]
  exact ((physicalFourierUnitary (H := ℂ)).norm_map _).symm

/-- The spatial factor has the exact finite-column bound of its actual L² kernel. -/
theorem hessianSpatialFactor_finiteFamily_bound (ψ : E → ℂ)
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E))
    (h3 : MemLp ψ 3 (volume : Measure E)) {n : ℕ}
    (f : Fin n → Spatial.OnePhonon) (hf : Orthonormal ℂ f) :
    (∑ j, ‖hessianSpatialFactor ψ h3 (f j)‖ ^ 2) ≤
      ‖hessianMomentumKernelClass (h2.toLp ψ)‖ ^ 2 := by
  simp_rw [norm_hessianSpatialFactor_eq_kernel ψ h1 h2 h3]
  exact kernelSectionOperator_finiteFamily_bound _ _
    (hf.comp_linearIsometryEquiv (physicalFourierUnitary (H := ℂ)))

/-- No trace-class assumption is needed to obtain summable spatial columns. -/
theorem hessianSpatialFactor_column_summable (ψ : E → ℂ)
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E))
    (h3 : MemLp ψ 3 (volume : Measure E))
    (f : ℕ → Spatial.OnePhonon) (hf : Orthonormal ℂ f) :
    Summable (fun j => ‖hessianSpatialFactor ψ h3 (f j)‖ ^ 2) := by
  simp_rw [norm_hessianSpatialFactor_eq_kernel ψ h1 h2 h3]
  exact kernelSectionOperator_column_summable _ _
    (hf.comp_linearIsometryEquiv (physicalFourierUnitary (H := ℂ)))

/-- The concrete kernel norm controls the full spatial column sum. -/
theorem hessianSpatialFactor_column_tsum_le (ψ : E → ℂ)
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E))
    (h3 : MemLp ψ 3 (volume : Measure E))
    (f : ℕ → Spatial.OnePhonon) (hf : Orthonormal ℂ f) :
    (∑' j, ‖hessianSpatialFactor ψ h3 (f j)‖ ^ 2) ≤
      ‖hessianMomentumKernelClass (h2.toLp ψ)‖ ^ 2 := by
  simp_rw [norm_hessianSpatialFactor_eq_kernel ψ h1 h2 h3]
  exact kernelSectionOperator_column_tsum_le _ _
    (hf.comp_linearIsometryEquiv (physicalFourierUnitary (H := ℂ)))

end Spatial.Analysis
