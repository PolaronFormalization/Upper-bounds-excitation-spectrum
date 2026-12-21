import ExcitationUpperBound.Pekar.Hessian.HessianSpatialFactor
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneFourierNorm

/-! The actual negative-order pairing behind Hessian factor domination. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
local notation "E" => Spatial.EuclideanSpace3

private lemma hessian_weighted_scalar_pairing (p : E) (z w : ℂ) :
    ⟪hessianSmoothingWeight p • z,
      (sobolevPolynomialWeight 1 p : ℂ) * w⟫_ℂ = ⟪z, w⟫_ℂ := by
  have hs : 0 < Real.sqrt (1 + ‖p‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hw : sobolevPolynomialWeight 1 p = Real.sqrt (1 + ‖p‖ ^ 2) := by
    simp only [sobolevPolynomialWeight, Nat.cast_one, Real.sqrt_eq_rpow]
  rw [hw]
  change ⟪(Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • z,
    (Real.sqrt (1 + ‖p‖ ^ 2) : ℂ) • w⟫_ℂ = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left,
    inner_smul_right]
  simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hs.ne', Complex.ofReal_one, one_mul]

/-- The Fourier smoothing factor pairs exactly with the original H¹ graph. -/
theorem hessianRieszProduct_inner_eq_weighted (ψ : E → ℂ)
    (h3 : MemLp ψ 3 (volume : Measure E)) (η : Spatial.OnePhonon)
    (g : SobolevWeakSpace 1) :
    ⟪hessianRieszProduct ψ h3 η, g.val (SobolevMultiIndex.zero 1)⟫_ℂ =
      ⟪hessianFourierFactor ψ h3 η, sobolevWeightedFourierClass g⟫_ℂ := by
  rw [← (physicalFourierUnitary (H := ℂ)).inner_map_map
    (hessianRieszProduct ψ h3 η) (g.val (SobolevMultiIndex.zero 1))]
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  have hh := hessianFourierSmoothing_ae
    (physicalFourierUnitary (H := ℂ) (hessianRieszProduct ψ h3 η))
  change hessianFourierFactor ψ h3 η =ᵐ[volume]
    (fun p : E => hessianSmoothingWeight p •
      physicalFourierUnitary (H := ℂ) (hessianRieszProduct ψ h3 η) p) at hh
  filter_upwards [hh, sobolevWeightedFourierClass_ae g] with p hp hg
  rw [hp, hg]
  exact (hessian_weighted_scalar_pairing p _ _).symm

/-- Plancherel and the exact order-one graph norm give the required H⁻¹ bound. -/
theorem norm_hessianRieszProduct_inner_le (ψ : E → ℂ)
    (h3 : MemLp ψ 3 (volume : Measure E)) (η : Spatial.OnePhonon)
    (g : SobolevWeakSpace 1) :
    ‖⟪hessianRieszProduct ψ h3 η, g.val (SobolevMultiIndex.zero 1)⟫_ℂ‖ ≤
      ‖hessianSpatialFactor ψ h3 η‖ * ‖g‖ := by
  have hw : ‖sobolevWeightedFourierClass g‖ = ‖g‖ := by
    nlinarith [sobolevOrderOne_weightedFourierClass_norm_sq g,
      norm_nonneg (sobolevWeightedFourierClass g), norm_nonneg g]
  have hf : ‖hessianFourierFactor ψ h3 η‖ = ‖hessianSpatialFactor ψ h3 η‖ := by
    rw [← physicalFourier_hessianSpatialFactor ψ h3 η]
    exact (physicalFourierUnitary (H := ℂ)).norm_map _
  rw [hessianRieszProduct_inner_eq_weighted]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [hw, hf])

end Spatial.Analysis
