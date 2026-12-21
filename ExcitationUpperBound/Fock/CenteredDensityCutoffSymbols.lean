import ExcitationUpperBound.Fock.Density.BoundedDensityKernels
import StrongCoupling.Spatial.Fourier.Multipliers
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Bosons

def centeredDensityCutoffSymbol (g : Spatial.EuclideanSpace3 → ℝ) (α c : ℝ) (N n : ℕ)
    (Y : Spatial.Bosons.Coordinates n) : ℝ := if n ≤ N then α⁻¹ ^ 2 * ∑ i, g (Y i) - c else 0

def centeredDensityCutoffBound (α c C : ℝ) (N : ℕ) : ℝ := α⁻¹ ^ 2 * (N : ℝ) * C + |c|

theorem centeredDensityCutoffBound_nonneg (α c C : ℝ) (hC : 0 ≤ C) (N : ℕ) :
    0 ≤ centeredDensityCutoffBound α c C N := by
  unfold centeredDensityCutoffBound
  positivity

theorem centeredDensityCutoffSymbol_measurable (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (α c : ℝ) (N n : ℕ) : Measurable (centeredDensityCutoffSymbol g α c N n) := by
  change Measurable (fun Y : Spatial.Bosons.Coordinates n => if n ≤ N then
    α⁻¹ ^ 2 * ∑ i : Fin n, g (Y i) - c else 0)
  by_cases hn : n ≤ N
  · simp only [centeredDensityCutoffSymbol, if_pos hn]
    fun_prop
  · simp only [centeredDensityCutoffSymbol, if_neg hn]
    exact measurable_const

theorem centeredDensityCutoffSymbol_bound (g : Spatial.EuclideanSpace3 → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (α c : ℝ) (N n : ℕ) (Y : Spatial.Bosons.Coordinates n) :
    |centeredDensityCutoffSymbol g α c N n Y| ≤ centeredDensityCutoffBound α c C N := by
  by_cases hn : n ≤ N
  · rw [centeredDensityCutoffSymbol, if_pos hn]
    have hs : |∑ i, g (Y i)| ≤ (n : ℝ) * C := by
      calc
        _ ≤ ∑ i, |g (Y i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin n, C := Finset.sum_le_sum (fun i _ => hb (Y i))
        _ = _ := by simp
    calc
      _ ≤ |α⁻¹ ^ 2 * ∑ i, g (Y i)| + |c| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (α⁻¹ ^ 2 * ∑ i, g (Y i)) c
      _ = α⁻¹ ^ 2 * |∑ i, g (Y i)| + |c| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg α⁻¹)]
      _ ≤ α⁻¹ ^ 2 * ((n : ℝ) * C) + |c| :=
        add_le_add (mul_le_mul_of_nonneg_left hs (sq_nonneg α⁻¹)) le_rfl
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : (n : ℝ) ≤ (N : ℝ)) hC) (sq_nonneg α⁻¹)
        change α⁻¹ ^ 2 * ((n : ℝ) * C) + |c| ≤ α⁻¹ ^ 2 * (N : ℝ) * C + |c|
        exact add_le_add (by simpa only [mul_assoc] using h) le_rfl
  · rw [centeredDensityCutoffSymbol, if_neg hn, abs_zero]
    exact centeredDensityCutoffBound_nonneg α c C hC N

theorem centeredDensityCutoffSymbol_perm (g : Spatial.EuclideanSpace3 → ℝ)
    (α c : ℝ) (N n : ℕ) (τ : Equiv.Perm (Fin n)) (Y : Spatial.Bosons.Coordinates n) :
    centeredDensityCutoffSymbol g α c N n (fun i => Y (τ i)) = centeredDensityCutoffSymbol g α c N n Y := by
  by_cases hn : n ≤ N
  · simp only [centeredDensityCutoffSymbol, if_pos hn]
    exact congrArg (fun s : ℝ => α⁻¹ ^ 2 * s - c) (Equiv.sum_comp τ (fun i => g (Y i)))
  · simp only [centeredDensityCutoffSymbol, if_neg hn]

def centeredDensityCutoffAction (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (α c : ℝ) (N : ℕ) :
    Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  SpatialInteraction.boundedFockAction (centeredDensityCutoffSymbol g α c N)
    (centeredDensityCutoffSymbol_measurable g hg α c N) (centeredDensityCutoffBound α c C N)
    (centeredDensityCutoffBound_nonneg α c C hC N) (centeredDensityCutoffSymbol_bound g C hC hb α c N)
    (centeredDensityCutoffSymbol_perm g α c N)

theorem centeredDensityCutoffAction_kernel (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (α c : ℝ) (N : ℕ)
    (u : Spatial.Bosons.BosonicFockSpace) (n : ℕ) :
    ∀ᵐ Y ∂sectorMeasure n,
      SpatialInteraction.physicalSector n (centeredDensityCutoffAction g hg C hC hb α c N u n) Y =
        (centeredDensityCutoffSymbol g α c N n Y : ℂ) • SpatialInteraction.physicalSector n (u n) Y :=
  (SpatialInteraction.boundedFockSector_ae _ _ _ _ _ n (u n)).symm

end Spatial.Bosons
