import ExcitationUpperBound.Fiber.PhysicalWeylEnergyCompletion
import ExcitationUpperBound.Analysis.Riesz.RieszCoulombComposition
import ExcitationUpperBound.Trial.Momentum.MomentumDressing
import ExcitationUpperBound.Energy.Product.ProductEnergyCompletion

/-!
# The original full-space form with the momentum-dependent Pekar dressing

The imaginary real-field correction has zero real pairing with the
physical density. Its squared norm is exactly the physical parabola.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Spatial

open MeasureTheory Bosons Analysis SpatialInteraction.GrossTransform
open scoped InnerProductSpace

variable {I : Type*} [Countable I]

private theorem onePhonon_real_inner (f g : OnePhonon) :
    ⟪f,g⟫_ℝ = (⟪f,g⟫_ℂ).re := by
  have hr := norm_add_sq_real f g
  have hc := norm_add_sq (𝕜 := ℂ) f g
  change ‖f+g‖^2 = ‖f‖^2+2*(⟪f,g⟫_ℂ).re+‖g‖^2 at hc
  linarith

theorem pekarPhysicalResidualDensityField_real
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace) :
    ∀ᵐ x ∂volume, (pekarPhysicalResidualDensityField bF G x).im = 0 := by
  obtain ⟨h1,h3,he⟩ := pekarPhysicalResidualDensityField_eq_riesz bF G
  rw [he]
  exact rieszDual_realDensity_im_ae h1 h3

theorem pekarPhysicalResidualDensityField_dressing_pairing
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (hα : α ≠ 0) (P : Spatial.EuclideanSpace3) :
    (((α⁻¹ : ℝ) : ℂ) *
      ⟪pekarPhysicalResidualDensityField bF G,pekarCoherentDisplacement α P⟫_ℂ).re =
      ⟪pekarChosenField,pekarPhysicalResidualDensityField bF G⟫_ℝ := by
  have hη : (⟪pekarPhysicalResidualDensityField bF G,
      hessianRealFieldInclusion (pekarMomentumCorrection α P)⟫_ℂ).im = 0 := by
    apply L2.inner_im_eq_zero_of_ae_real _ _ (pekarPhysicalResidualDensityField_real bF G)
    filter_upwards [hessianRealFieldInclusion_ae (pekarMomentumCorrection α P)] with x hx
    rw [hx]
    exact Complex.ofReal_im _
  rw [pekarCoherentDisplacement, inner_smul_right, ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hα, Complex.ofReal_one, one_mul,
    momentumDressedPekarField, inner_sub_right, inner_smul_right, Complex.sub_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, hη, sub_zero,
    sub_zero, onePhonon_real_inner]
  exact inner_re_symm (𝕜 := ℂ) _ _

/-- Exact centered full-space energy, with the physical momentum dressing.
The state and all number operators are those of the original singular form. -/
theorem fullSpacePhysicalForm_momentum_pekar_completion
    (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (α : ℝ) (hα : 1 ≤ α) (P : Spatial.EuclideanSpace3) (u : Spatial.Bosons.FreeFormDomain)
    (G : ResidualElectronSobolevSpace Spatial.Bosons.BosonicFockSpace)
    (hG : G.val (SobolevMultiIndex.zero 1) = u.val)
    (hgrad : residualElectronGradientNorm G =
      ‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖) :
    (fullSpacePhysicalForm α hα
      (show freeFormOperator.domain from constantWeylFormInput (pekarCoherentDisplacement α P) u)
      (show freeFormOperator.domain from constantWeylFormInput (pekarCoherentDisplacement α P) u)).re -
      (pekarMassEnergy 1 + ‖P‖^2/(2*α^4*landauPekarMass))*‖u.val‖^2 =
      pekarPhysicalElectronForm bF pekarCenteredMinimizer G +
        α⁻¹^2 * ‖Spatial.Bosons.physicalNumberPower (1/2) (uniformRootInput u)‖^2 +
        physicalShiftedInteraction α hα (momentumDressedPekarField α P) u := by
  have ha : α ≠ 0 := by linarith
  have hw := fullSpacePhysicalForm_weyl bF α hα u G hG (pekarCoherentDisplacement α P)
  rw [fullSpacePhysicalForm_diagonal_kinetic α hα u,
    pekarPhysicalResidualDensityField_dressing_pairing bF G α ha P] at hw
  rw [pekarPhysicalElectronForm_eq_gradient, hG, hgrad]
  have hs : α⁻¹^2 * ‖pekarCoherentDisplacement α P‖^2 =
      pekarMassEnergy 1 + ‖P‖^2/(2*α^4*landauPekarMass) - 3*pekarMassEnergy 1 := by
    rw [pekarCoherentDisplacement,weylDisplacement_scaled_norm α ha]
    linarith [pekarDressedScalarCenter α ha P]
  unfold physicalShiftedInteraction
  change _ - _ = _ - _ - 2*⟪pekarChosenField,pekarPhysicalResidualDensityField bF G⟫_ℝ + _ + _
  change _ = _ + α⁻¹^2 *
    (2*(inner ℂ u.val ((ordinaryAnnihilationHalfMap (pekarCoherentDisplacement α P)).compLpL 2 volume
      (originalNumberGraphFamily u))).re + ‖pekarCoherentDisplacement α P‖^2*‖u.val‖^2) - _ at hw
  change _ = _ - _ - _ + _ + (-2*_ + 2*α⁻¹^2*
    (inner ℂ u.val ((ordinaryAnnihilationHalfMap (pekarCoherentDisplacement α P)).compLpL 2 volume
      (originalNumberGraphFamily u))).re)
  nlinarith only [hw,hs]

end Spatial
