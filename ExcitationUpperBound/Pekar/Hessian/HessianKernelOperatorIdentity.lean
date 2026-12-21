import ExcitationUpperBound.Pekar.Hessian.HessianSpatialFactor
import ExcitationUpperBound.Pekar.Hessian.HessianAnnularKernelIdentification
import ExcitationUpperBound.Pekar.Hessian.HessianAnnularDensity

/-! Exact Fourier representation of the actual bounded spatial factor,
extended from the proved dense annular core by genuine continuity. -/
noncomputable section
open MeasureTheory Filter Set
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

private lemma hessianFourierFactor_annular_ae (ψ : E → ℂ)
    (hψ1 : Integrable ψ (volume : Measure E)) (hψ3 : MemLp ψ 3 (volume : Measure E))
    (η : Spatial.OnePhonon) (φ : CompactSchwartzTest) (δ : ℝ) (hδ : 0 < δ)
    (hφ : ∀ k : E, ‖k‖ < δ → φ.val k = 0)
    (hF : physicalFourierUnitary (H := ℂ) η =ᵐ[volume] (φ.val : E → ℂ)) :
    hessianFourierFactor ψ hψ3 η =ᵐ[volume] (fun p : E => hessianSmoothingWeight p •
      physicalFourierIntegral (fun x : E => ψ x * rieszSobolevOperator η x) p) := by
  let f : E → ℂ := fun x => ψ x * rieszSobolevOperator η x
  let v := hessianRieszProduct ψ hψ3 η
  have hv : v =ᵐ[volume] f := hessianRieszProduct_ae ψ hψ3 η
  have h2 : MemLp f 2 (volume : Measure E) := memLp_hessianRieszProduct ψ hψ3 η
  have h1 : Integrable f (volume : Measure E) :=
    (hessian_annular_kernel_action ψ hψ1 η φ δ hδ hφ hF 0).1
  have hc : h2.toLp f = v := Lp.ext (h2.coeFn_toLp.trans hv.symm)
  have hft := physicalFourierIntegral_compat f h1 h2
  rw [hc] at hft
  have hw := hessianFourierSmoothing_ae (physicalFourierUnitary (H := ℂ) v)
  change hessianFourierFactor ψ hψ3 η =ᵐ[volume] (fun p : E => hessianSmoothingWeight p •
    physicalFourierUnitary (H := ℂ) v p) at hw
  filter_upwards [hw, hft] with p hp hfp
  exact hp.trans (congrArg (fun z : ℂ => hessianSmoothingWeight p • z) hfp.symm)

lemma hessianFourierFactor_annular_eq (ψ : E → ℂ)
    (hψ1 : Integrable ψ (volume : Measure E)) (hψ2 : MemLp ψ 2 (volume : Measure E))
    (hψ3 : MemLp ψ 3 (volume : Measure E)) (η : Spatial.OnePhonon)
    (φ : CompactSchwartzTest) (δ : ℝ) (hδ : 0 < δ)
    (hφ : ∀ k : E, ‖k‖ < δ → φ.val k = 0)
    (hF : physicalFourierUnitary (H := ℂ) η =ᵐ[volume] (φ.val : E → ℂ)) :
    hessianFourierFactor ψ hψ3 η =
      hessianMomentumKernelOperator (hψ2.toLp ψ) (physicalFourierUnitary (H := ℂ) η) := by
  apply Lp.ext
  exact (hessianFourierFactor_annular_ae ψ hψ1 hψ3 η φ δ hδ hφ hF).trans
    (hessianMomentumKernelOperator_annular_ae ψ hψ1 hψ2 η φ δ hδ hφ hF).symm

/-- Both actual operators are bounded. The independently proved dense
annular domain therefore identifies them on all original L² inputs. -/
theorem hessianFourierFactor_eq_kernel (ψ : E → ℂ)
    (hψ1 : Integrable ψ (volume : Measure E)) (hψ2 : MemLp ψ 2 (volume : Measure E))
    (hψ3 : MemLp ψ 3 (volume : Measure E)) :
    hessianFourierFactor ψ hψ3 =
      (hessianMomentumKernelOperator (hψ2.toLp ψ)).comp
        (physicalFourierUnitary (H := ℂ)).toLinearIsometry.toContinuousLinearMap := by
  let L := hessianFourierFactor ψ hψ3
  let M := (hessianMomentumKernelOperator (hψ2.toLp ψ)).comp
    (physicalFourierUnitary (H := ℂ)).toLinearIsometry.toContinuousLinearMap
  have hclosed : IsClosed {η : Spatial.OnePhonon | L η = M η} :=
    isClosed_eq L.continuous M.continuous
  have hon : (physicalFourierUnitary (H := ℂ)) ⁻¹' annularFourierCore ⊆
      {η : Spatial.OnePhonon | L η = M η} := by
    intro η hη
    rcases hη with ⟨φ, δ, hδ, hzero, heq⟩
    have hF : physicalFourierUnitary (H := ℂ) η =ᵐ[volume] (φ.val : E → ℂ) := by
      rw [← heq]
      exact CompactSchwartzTest.toLp_ae 2 φ
    exact hessianFourierFactor_annular_eq ψ hψ1 hψ2 hψ3 η φ δ hδ hzero hF
  apply ContinuousLinearMap.ext
  intro η
  exact (closure_minimal hon hclosed) (dense_hessianAnnularInputCore η)

/-- The source B has precisely the asserted normalized momentum kernel
under the existing physical unitary, on every L² vector. -/
theorem physicalFourier_hessianSpatialFactor_eq_kernel (ψ : E → ℂ)
    (hψ1 : Integrable ψ (volume : Measure E)) (hψ2 : MemLp ψ 2 (volume : Measure E))
    (hψ3 : MemLp ψ 3 (volume : Measure E)) (η : Spatial.OnePhonon) :
    physicalFourierUnitary (H := ℂ) (hessianSpatialFactor ψ hψ3 η) =
      hessianMomentumKernelOperator (hψ2.toLp ψ) (physicalFourierUnitary (H := ℂ) η) := by
  rw [physicalFourier_hessianSpatialFactor, hessianFourierFactor_eq_kernel ψ hψ1 hψ2 hψ3]
  rfl

end Spatial.Analysis
