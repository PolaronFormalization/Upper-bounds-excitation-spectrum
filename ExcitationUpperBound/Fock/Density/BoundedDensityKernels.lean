import ExcitationUpperBound.Fock.Density.BoundedDensityOperators
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Bosons

theorem boundedDensityMean_kernel (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (u : Spatial.Bosons.BosonicFockSpace) (n : ℕ) :
    ∀ᵐ Y ∂sectorMeasure n,
      SpatialInteraction.physicalSector n (boundedDensityMean g hg C hC hb u n) Y =
        (boundedDensitySectorMean g n Y : ℂ) • SpatialInteraction.physicalSector n (u n) Y :=
  (fockSpatialMultiplier_ae _ _ _ _ _ u n).symm

theorem boundedDensitySectorMean_mul_number (g : Spatial.EuclideanSpace3 → ℝ)
    (n : ℕ) (Y : Spatial.Bosons.Coordinates n) :
    boundedDensitySectorMean g n Y * (n : ℝ) = ∑ i, g (Y i) := by
  by_cases hn : n = 0
  · subst n
    simp [boundedDensitySectorMean]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold boundedDensitySectorMean
  field_simp [hn']

/-- Literal original configuration action of dGamma(g), including vacuum. -/
theorem boundedDensityOnNumber_kernel (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (u : Spatial.Bosons.numberOperator.domain) (n : ℕ) :
    ∀ᵐ Y ∂sectorMeasure n,
      SpatialInteraction.physicalSector n (boundedDensityOnNumber g hg C hC hb u n) Y =
        ((∑ i, g (Y i) : ℝ) : ℂ) • SpatialInteraction.physicalSector n (u.val n) Y := by
  have hn : SpatialInteraction.physicalSector n (Spatial.Bosons.numberOperator u n) =
      (n : ℂ) • SpatialInteraction.physicalSector n (u.val n) := by
    rw [Spatial.Bosons.numberDiagonal_apply, map_smul]
  have hs := Lp.coeFn_smul (n : ℂ) (SpatialInteraction.physicalSector n (u.val n))
  filter_upwards [boundedDensityMean_kernel g hg C hC hb (Spatial.Bosons.numberOperator u) n, hs] with Y hY hS
  change SpatialInteraction.physicalSector n (boundedDensityMean g hg C hC hb (Spatial.Bosons.numberOperator u) n) Y = _
  rw [hY, hn, hS]
  change (boundedDensitySectorMean g n Y : ℂ) •
    ((n : ℂ) • (SpatialInteraction.physicalSector n (u.val n) Y : ℂ)) = _
  rw [smul_smul]
  have he : (boundedDensitySectorMean g n Y : ℂ) * (n : ℂ) =
      ((∑ i, g (Y i) : ℝ) : ℂ) := by
    exact_mod_cast boundedDensitySectorMean_mul_number g n Y
  rw [he]

end Spatial.Bosons
