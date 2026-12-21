import ExcitationUpperBound.Fock.CenteredDensityCutoffSymbols
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Bosons

/-- The centered empirical multiplier is literally the scaled original
dGamma(g) minus its scalar center on the SAME original hard cutoff. -/
theorem centeredDensityCutoffAction_on_number (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (α c : ℝ) (N : ℕ) (u : Spatial.Bosons.numberOperator.domain) (hu : cutoff Spatial.Bosons.Sector N u.val = u.val) :
    centeredDensityCutoffAction g hg C hC hb α c N u.val =
      ((α⁻¹ ^ 2 : ℝ) : ℂ) • boundedDensityOnNumber g hg C hC hb u - (c : ℂ) • u.val := by
  apply lp.ext
  funext n
  apply (SpatialInteraction.physicalSector n).injective
  have hR : SpatialInteraction.physicalSector n
      ((((α⁻¹ ^ 2 : ℝ) : ℂ) • boundedDensityOnNumber g hg C hC hb u - (c : ℂ) • u.val) n) =
      ((α⁻¹ ^ 2 : ℝ) : ℂ) • SpatialInteraction.physicalSector n (boundedDensityOnNumber g hg C hC hb u n) -
        (c : ℂ) • SpatialInteraction.physicalSector n (u.val n) := by
    change SpatialInteraction.physicalSector n
      (((α⁻¹ ^ 2 : ℝ) : ℂ) • boundedDensityOnNumber g hg C hC hb u n - (c : ℂ) • u.val n) = _
    rw [map_sub, map_smul, map_smul]
  rw [hR]
  apply Lp.ext
  have hzero : ∀ᵐ Y ∂sectorMeasure n, (0 : Spatial.Bosons.AmbientSector n) Y = 0 := Lp.coeFn_zero ℂ 2 (sectorMeasure n)
  filter_upwards [centeredDensityCutoffAction_kernel g hg C hC hb α c N u.val n,
    boundedDensityOnNumber_kernel g hg C hC hb u n,
    Lp.coeFn_sub (((α⁻¹ ^ 2 : ℝ) : ℂ) • SpatialInteraction.physicalSector n (boundedDensityOnNumber g hg C hC hb u n))
      ((c : ℂ) • SpatialInteraction.physicalSector n (u.val n)),
    Lp.coeFn_smul ((α⁻¹ ^ 2 : ℝ) : ℂ) (SpatialInteraction.physicalSector n (boundedDensityOnNumber g hg C hC hb u n)),
    Lp.coeFn_smul (c : ℂ) (SpatialInteraction.physicalSector n (u.val n)), hzero] with Y hM hG hSub hA hCen hZ
  rw [hM, hSub, Pi.sub_apply, hA, hCen]
  change (centeredDensityCutoffSymbol g α c N n Y : ℂ) • SpatialInteraction.physicalSector n (u.val n) Y =
    ((α⁻¹ ^ 2 : ℝ) : ℂ) • SpatialInteraction.physicalSector n (boundedDensityOnNumber g hg C hC hb u n) Y -
      (c : ℂ) • SpatialInteraction.physicalSector n (u.val n) Y
  rw [hG]
  by_cases hn : n ≤ N
  · rw [centeredDensityCutoffSymbol, if_pos hn, Complex.ofReal_sub, Complex.ofReal_mul,
      sub_smul, smul_smul]
  · have hz : u.val n = 0 := by
      have h := congrArg (fun v : Spatial.Bosons.BosonicFockSpace => v n) hu
      rw [cutoff_apply, if_neg hn] at h
      exact h.symm
    have hk : SpatialInteraction.physicalSector n (u.val n) = 0 := by rw [hz, map_zero]
    have hy : SpatialInteraction.physicalSector n (u.val n) Y = 0 :=
      (congrArg (fun v : Spatial.Bosons.AmbientSector n => v Y) hk).trans hZ
    rw [hy]
    simp only [smul_zero, sub_self]

end Spatial.Bosons
