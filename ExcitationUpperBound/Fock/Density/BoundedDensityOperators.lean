import StrongCoupling.Spatial.Energy.ConfigurationWeightedFields
import StrongCoupling.Spatial.Fock.NumberConjugation
import ExcitationUpperBound.Analysis.LpTranslations
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Bosons

/-- Sector average of the literal bounded one-particle test. Its vacuum value
is zero, so composition with N gives the unnormalized density sum. -/
def boundedDensitySectorMean (g : Spatial.EuclideanSpace3 → ℝ) (n : ℕ)
    (Y : Spatial.Bosons.Coordinates n) : ℝ := (n : ℝ)⁻¹ * ∑ i, g (Y i)

theorem boundedDensitySectorMean_measurable (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (n : ℕ) : Measurable (boundedDensitySectorMean g n) := by
  change Measurable (fun Y : Spatial.Bosons.Coordinates n => (n : ℝ)⁻¹ * ∑ i : Fin n, g (Y i))
  have hs : Measurable (fun Y : Spatial.Bosons.Coordinates n => ∑ i : Fin n, g (Y i)) := by
    fun_prop
  exact measurable_const.mul hs

theorem boundedDensitySectorMean_bound (g : Spatial.EuclideanSpace3 → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (n : ℕ) (Y : Spatial.Bosons.Coordinates n) :
    |boundedDensitySectorMean g n Y| ≤ C := by
  by_cases hn : n = 0
  · subst n
    simpa [boundedDensitySectorMean] using hC
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hs : |∑ i, g (Y i)| ≤ (n : ℝ) * C := by
    calc
      _ ≤ ∑ i, |g (Y i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, C := Finset.sum_le_sum (fun i _ => hb (Y i))
      _ = _ := by simp
  unfold boundedDensitySectorMean
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le)]
  calc
    _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * C) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hp.le)
    _ = C := by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

theorem boundedDensitySectorMean_perm (g : Spatial.EuclideanSpace3 → ℝ)
    (n : ℕ) (τ : Equiv.Perm (Fin n)) (Y : Spatial.Bosons.Coordinates n) :
    boundedDensitySectorMean g n (fun i => Y (τ i)) = boundedDensitySectorMean g n Y := by
  unfold boundedDensitySectorMean
  congr 1
  exact Equiv.sum_comp τ (fun i => g (Y i))

def boundedDensityMean (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) :
    Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  fockSpatialMultiplier (fun n Y => (boundedDensitySectorMean g n Y : ℂ))
    (fun n => Complex.continuous_ofReal.measurable.comp (boundedDensitySectorMean_measurable g hg n))
    hC (fun n Y => by simpa only [Complex.norm_real, Real.norm_eq_abs] using
      boundedDensitySectorMean_bound g C hC hb n Y)
    (fun n τ Y => congrArg Complex.ofReal (boundedDensitySectorMean_perm g n τ Y))

theorem boundedDensityMean_opNorm (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) :
    ‖boundedDensityMean g hg C hC hb‖ ≤ C := fockSpatialMultiplier_norm _ _ _ _ _

/-- Native dGamma(g) on the ORIGINAL maximal strong number domain. -/
def boundedDensityOnNumber (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (u : Spatial.Bosons.numberOperator.domain) :
    Spatial.Bosons.BosonicFockSpace := boundedDensityMean g hg C hC hb (Spatial.Bosons.numberOperator u)

theorem boundedDensityOnNumber_bound (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (u : Spatial.Bosons.numberOperator.domain) :
    ‖boundedDensityOnNumber g hg C hC hb u‖ ≤ C * ‖Spatial.Bosons.numberOperator u‖ :=
  ((boundedDensityMean g hg C hC hb).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (boundedDensityMean_opNorm g hg C hC hb) (norm_nonneg _))

/-- Continuity in the original complete (N+1) graph, for the source core
extension of the strong density Weyl identity. -/
def boundedDensityStrongMap (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) :
    Spatial.Bosons.NumberWeightedDomain Spatial.Bosons.Sector 1 zero_le_one →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (boundedDensityMean g hg C hC hb).comp numberDomainNumber

theorem boundedDensityStrongMap_action (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (u : Spatial.Bosons.NumberWeightedDomain Spatial.Bosons.Sector 1 zero_le_one) :
    boundedDensityStrongMap g hg C hC hb u =
      boundedDensityOnNumber g hg C hC hb (numberDomainNumberInput u) := by
  change boundedDensityMean g hg C hC hb (numberDomainNumber u) = _
  rw [numberDomainNumber_apply]
  rfl

end Spatial.Bosons
