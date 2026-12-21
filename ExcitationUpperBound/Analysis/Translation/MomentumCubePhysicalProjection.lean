import ExcitationUpperBound.Analysis.Translation.MomentumCubeIntegratedError

/-! Physical-Fourier transport of the literal finite weighted-cell projection,
with the blueprint norm error. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- The source projection on the original physical one-phonon L² carrier. -/
def momentumCubePhysicalProjection (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  (physicalFourierUnitary (H := ℂ)).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((momentumCubeProjection Λ h hΛ y).comp
      (physicalFourierUnitary (H := ℂ)).toLinearIsometry.toContinuousLinearMap)

/-- The actual cutoff form factor, defined through the fixed physical Fourier convention. -/
def momentumCubePhysicalPacket (Λ : ℝ) (hΛ : 0 < Λ)
    (x : Spatial.EuclideanSpace3) : Spatial.OnePhonon :=
  physicalFourierUnitary.symm (momentumCubeCutoffPacket Λ hΛ x)

lemma momentumCubePhysicalProjection_fourier (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (f : Spatial.OnePhonon) :
    physicalFourierUnitary (momentumCubePhysicalProjection Λ h hΛ y f) =
      momentumCubeProjection Λ h hΛ y (physicalFourierUnitary f) := by
  exact (physicalFourierUnitary (H := ℂ)).apply_symm_apply
    (momentumCubeProjection Λ h hΛ y (physicalFourierUnitary f))

/-- Fourier transport preserves the literal projection error exactly. -/
lemma momentumCubePhysicalProjection_error_eq (Λ h : ℝ) (hΛ : 0 < Λ)
    (x y : Spatial.EuclideanSpace3) :
    ‖momentumCubePhysicalPacket Λ hΛ x -
      momentumCubePhysicalProjection Λ h hΛ y (momentumCubePhysicalPacket Λ hΛ x)‖ =
    ‖momentumCubeCutoffPacket Λ hΛ x -
      momentumCubeProjection Λ h hΛ y (momentumCubeCutoffPacket Λ hΛ x)‖ := by
  rw [← physicalFourierUnitary.norm_map
    (momentumCubePhysicalPacket Λ hΛ x -
      momentumCubePhysicalProjection Λ h hΛ y (momentumCubePhysicalPacket Λ hΛ x)),
    map_sub, momentumCubePhysicalProjection_fourier]
  change ‖physicalFourierUnitary (physicalFourierUnitary.symm _) -
    momentumCubeProjection Λ h hΛ y (physicalFourierUnitary (physicalFourierUnitary.symm _))‖ = _
  simp only [physicalFourierUnitary.apply_symm_apply]

/-- Explicit universal constant for the source h|x-y|sqrtΛ estimate. -/
def momentumCubeErrorConstant : ℝ := Real.sqrt (21 * unitBallVolume)

lemma momentumCubeErrorConstant_nonneg : 0 ≤ momentumCubeErrorConstant := Real.sqrt_nonneg _

/-- Exact norm endpoint, with no change in the literal finite-cube projection. -/
theorem momentumCubePhysicalProjection_error_le (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (x y : Spatial.EuclideanSpace3) :
    ‖momentumCubePhysicalPacket Λ hΛ x -
      momentumCubePhysicalProjection Λ h hΛ y (momentumCubePhysicalPacket Λ hΛ x)‖ ≤
      momentumCubeErrorConstant * h * ‖x - y‖ * Real.sqrt Λ := by
  rw [momentumCubePhysicalProjection_error_eq]
  have hs := momentumCubeProjection_error_sq Λ h hΛ hh x y
  have hC : momentumCubeErrorConstant ^ 2 = 21 * unitBallVolume :=
    Real.sq_sqrt (mul_nonneg (by norm_num) unitBallVolume_pos.le)
  have hΛsq : Real.sqrt Λ ^ 2 = Λ := Real.sq_sqrt hΛ.le
  have hp : 0 ≤ momentumCubeErrorConstant * h * ‖x - y‖ * Real.sqrt Λ :=
    mul_nonneg (mul_nonneg (mul_nonneg momentumCubeErrorConstant_nonneg hh.le) (norm_nonneg _))
      (Real.sqrt_nonneg _)
  have he : (momentumCubeErrorConstant * h * ‖x - y‖ * Real.sqrt Λ) ^ 2 =
      (21 * unitBallVolume) * h ^ 2 * ‖x - y‖ ^ 2 * Λ := by
    rw [mul_pow, mul_pow, mul_pow, hC, hΛsq]
  nlinarith [norm_nonneg (momentumCubeCutoffPacket Λ hΛ x -
    momentumCubeProjection Λ h hΛ y (momentumCubeCutoffPacket Λ hΛ x))]

end Spatial.Analysis
