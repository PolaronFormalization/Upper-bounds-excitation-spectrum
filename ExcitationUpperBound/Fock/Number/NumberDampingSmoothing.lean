import ExcitationUpperBound.Fock.Number.NumberDampedWeyl
import StrongCoupling.Spatial.Fourier.SecondQuantizationNaturality
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Number damping into the original number form domain

The smoothing map is a literal sector multiplier. The estimates therefore
apply to the original creation and annihilation operators, rather than to
an abstract substitute for their domains.
-/

noncomputable section

namespace Spatial.Bosons

open Spatial.HilbertSpace

/-- A fixed bound for the number-half smoothing of strict damping. -/
def numberDampingHalfConstant (r : ℝ) : ℝ := 1 / (1 - r) ^ 2

theorem numberDampingHalfConstant_nonneg (r : ℝ) : 0 ≤ numberDampingHalfConstant r := by
  unfold numberDampingHalfConstant
  positivity

private theorem numberDampingHalfCoefficient_bound (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    0 ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * r ^ n ∧
    ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * r ^ n ≤ numberDampingHalfConstant r := by
  have hs : HasSum (fun k : ℕ => ((k : ℝ) + 1) * r ^ k) (numberDampingHalfConstant r) := by
    simpa only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, numberDampingHalfConstant] using
      hasSum_choose_mul_geometric_of_norm_lt_one 1
        (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
  refine ⟨mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg hr0 _), ?_⟩
  have hn : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hhalf : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ (n : ℝ) + 1 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1/2 : ℝ) ≤ 1)
  calc
    _ ≤ ((n : ℝ) + 1) * r ^ n := mul_le_mul_of_nonneg_right hhalf (pow_nonneg hr0 n)
    _ ≤ ∑' k : ℕ, ((k : ℝ) + 1) * r ^ k :=
      hs.summable.le_tsum n (fun k _ => mul_nonneg (by positivity) (pow_nonneg hr0 k))
    _ = _ := hs.tsum_eq

private theorem numberDampingHalfFiber_bound (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ‖((((n : ℝ) + 1) ^ (1/2 : ℝ) * r ^ n : ℝ) : ℂ) •
      ContinuousLinearMap.id ℂ (Spatial.Bosons.Sector n)‖ ≤ numberDampingHalfConstant r := by
  have hn := numberDampingHalfCoefficient_bound r hr0 hr1 n
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn.1]
  exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := Spatial.Bosons.Sector n)) hn.1).trans
    (by simpa only [mul_one] using hn.2)

private def numberDampingHalfCoordinates (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  diagonalMap (fun n => ((((n : ℝ) + 1) ^ (1/2 : ℝ) * r ^ n : ℝ) : ℂ) •
    ContinuousLinearMap.id ℂ (Spatial.Bosons.Sector n)) (numberDampingHalfConstant_nonneg r)
      (numberDampingHalfFiber_bound r hr0 hr1)

/-- The true sectorwise damping, taking values in the existing complete
number-half graph. -/
def numberDampingHalfMap (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Spatial.Bosons.BosonicFockSpace →L[ℂ] PhononNumberFormGraph :=
  (Spatial.Bosons.numberReciprocalIsometry Spatial.Bosons.Sector (1/2) (by norm_num)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (numberDampingHalfCoordinates r hr0 hr1)

theorem numberDampingHalfMap_norm (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (u : Spatial.Bosons.BosonicFockSpace) :
    ‖numberDampingHalfMap r hr0 hr1 u‖ ≤ numberDampingHalfConstant r * ‖u‖ := by
  change ‖Spatial.Bosons.numberReciprocalIsometry Spatial.Bosons.Sector (1/2) (by norm_num)
    (numberDampingHalfCoordinates r hr0 hr1 u)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact diagonal_norm_bound _ (numberDampingHalfConstant_nonneg r)
    (numberDampingHalfFiber_bound r hr0 hr1) u

/-- Forgetting the graph norm recovers the original damping exactly. -/
theorem numberDampingHalfMap_ambient (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (u : Spatial.Bosons.BosonicFockSpace) :
    numberDomainEmbedding (1/2) (by norm_num) (numberDampingHalfMap r hr0 hr1 u) =
      numberDamping r (by rw [abs_of_nonneg hr0]; exact hr1.le) u := by
  rw [numberDomainEmbedding_apply]
  change (Spatial.Bosons.numberWeightedGraph Spatial.Bosons.Sector (1/2) (by norm_num)).domain.subtype
    (Spatial.Bosons.numberReciprocalIsometry Spatial.Bosons.Sector (1/2) (by norm_num) (numberDampingHalfCoordinates r hr0 hr1 u)) = _
  rw [Spatial.Bosons.numberReciprocalIsometry_ambient]
  apply lp.ext
  funext n
  rw [Spatial.Bosons.numberGraphEmbedding_apply, numberDamping_sector]
  change ((((n : ℝ) + 1) ^ (-(1/2 : ℝ)) : ℝ) : ℂ) •
      (((((n : ℝ) + 1) ^ (1/2 : ℝ) * r ^ n : ℝ) : ℂ) • u n) = _
  rw [smul_smul, ← Complex.ofReal_mul, Real.rpow_neg (by positivity),
    ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)), one_mul]

theorem numberDamping_mul (r s : ℝ) (hr : |r| ≤ 1) (hs : |s| ≤ 1) (u : Spatial.Bosons.BosonicFockSpace) :
    numberDamping r hr (numberDamping s hs u) =
      numberDamping (r*s) (by rw [abs_mul]; exact (mul_le_mul hr hs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) u := by
  apply lp.ext
  funext n
  simp only [numberDamping_sector, smul_smul, mul_pow, Complex.ofReal_mul]

end Spatial.Bosons
