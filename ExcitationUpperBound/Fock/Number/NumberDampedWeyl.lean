import StrongCoupling.Spatial.Fock.Weyl
import StrongCoupling.Spatial.Fourier.ConfigurationTranslations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import ExcitationUpperBound.Analysis.LpTranslations

/-!
# Exact symmetric number damping of a Weyl operator

The damping map is the actual sectorwise multiplier `rⁿ`. Agreement on
exponential vectors proves the exact operator identity, and its norm bound
follows from the contraction property and the existing Weyl unitaries.
-/

noncomputable section

namespace Spatial.Bosons

open Spatial.HilbertSpace
open scoped InnerProductSpace

private theorem sectorNumberDamping_norm_le (r : ℝ) (hr : |r| ≤ 1) (n : ℕ) :
    ‖((r ^ n : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Spatial.Bosons.Sector n)‖ ≤ 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
  simpa only [one_mul] using mul_le_mul (pow_le_one₀ (abs_nonneg r) hr)
    (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := Spatial.Bosons.Sector n))
    (norm_nonneg _) zero_le_one

/-- The bounded original number damping `rᴺ`, defined sector by sector. -/
def numberDamping (r : ℝ) (hr : |r| ≤ 1) : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  diagonalMap (fun n => ((r ^ n : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Spatial.Bosons.Sector n))
    zero_le_one (sectorNumberDamping_norm_le r hr)

@[simp] theorem numberDamping_sector (r : ℝ) (hr : |r| ≤ 1)
    (u : Spatial.Bosons.BosonicFockSpace) (n : ℕ) :
    numberDamping r hr u n = ((r ^ n : ℝ) : ℂ) • u n := rfl

theorem numberDamping_norm_le (r : ℝ) (hr : |r| ≤ 1) : ‖numberDamping r hr‖ ≤ 1 :=
  diagonalMap_opNorm _ zero_le_one (sectorNumberDamping_norm_le r hr)

theorem numberDamping_norm_apply_le (r : ℝ) (hr : |r| ≤ 1) (u : Spatial.Bosons.BosonicFockSpace) :
    ‖numberDamping r hr u‖ ≤ ‖u‖ :=
  ((numberDamping r hr).le_opNorm u).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (numberDamping_norm_le r hr) (norm_nonneg u))

/-- Number damping has its literal coherent-vector action. -/
theorem numberDamping_exponentialVector (r : ℝ) (hr : |r| ≤ 1) (g : Spatial.Bosons.OneBoson) :
    numberDamping r hr (exponentialVector g) = exponentialVector (r • g) := by
  apply lp.ext
  funext n
  simp only [numberDamping_sector, exponentialVector_apply, exponentialRaw,
    RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal,
    tensorPower_smul, Complex.ofReal_pow, smul_smul]
  congr 1
  ring

/-- The actual damping is symmetric on Fock space. -/
theorem numberDamping_inner (r : ℝ) (hr : |r| ≤ 1) (u v : Spatial.Bosons.BosonicFockSpace) :
    ⟪numberDamping r hr u, v⟫_ℂ = ⟪u, numberDamping r hr v⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  simp only [numberDamping_sector, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

theorem numberDamping_square_parameter (r : ℝ) (hr : |r| ≤ 1) : |r ^ 2| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg r) hr

private theorem dampedWeyl_coefficient_identity (r N : ℝ) (z : ℂ) :
    Complex.exp (-(N : ℂ) / 2 - (r : ℂ) * z) =
      Complex.exp (-(((1 - r ^ 2) / (2 * (1 + r ^ 2)) * N : ℝ) : ℂ)) *
        Complex.exp (-(((r / (1 + r ^ 2)) ^ 2 * N : ℝ) : ℂ) / 2 -
          ((r / (1 + r ^ 2) : ℝ) : ℂ) * z) *
        Complex.exp (-(((r / (1 + r ^ 2)) ^ 2 * N : ℝ) : ℂ) / 2 -
          ((r / (1 + r ^ 2) : ℝ) : ℂ) *
            (((r ^ 2 : ℝ) : ℂ) * z +
              (((r ^ 2 * (r / (1 + r ^ 2)) * N : ℝ) : ℂ)))) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  have hden : (1 : ℂ) + (r : ℂ) ^ 2 ≠ 0 := by
    have h : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
    exact_mod_cast h
  field_simp
  ring

/-- Exact symmetric damping identity. The Weyl displacements on the right
have the same sign; the middle damping parameter is `r²`. -/
theorem numberDamping_weyl_numberDamping
    (r : ℝ) (hr : |r| ≤ 1) (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.BosonicFockSpace) :
    numberDamping r hr (Spatial.Bosons.weylUnitary f (numberDamping r hr u)) =
      ((Real.exp (-((1 - r ^ 2) / (2 * (1 + r ^ 2)) * ‖f‖ ^ 2)) : ℝ) : ℂ) •
        Spatial.Bosons.weylUnitary ((r / (1 + r ^ 2)) • f)
          (numberDamping (r ^ 2) (numberDamping_square_parameter r hr)
            (Spatial.Bosons.weylUnitary ((r / (1 + r ^ 2)) • f) u)) := by
  let a := r / (1 + r ^ 2)
  let q := r ^ 2
  let D := numberDamping r hr
  let D₂ := numberDamping (r ^ 2) (numberDamping_square_parameter r hr)
  let δ : ℂ := ((Real.exp (-((1 - r ^ 2) / (2 * (1 + r ^ 2)) * ‖f‖ ^ 2)) : ℝ) : ℂ)
  have he : (D.comp (Spatial.Bosons.weylUnitary f : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace)).comp D =
      δ • (((Spatial.Bosons.weylUnitary (a • f) : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace).comp D₂).comp
        (Spatial.Bosons.weylUnitary (a • f) : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace)) := by
    apply Spatial.Bosons.exponentialVector_ext
    intro g
    change numberDamping r hr (Spatial.Bosons.weylUnitary f (numberDamping r hr (exponentialVector g))) =
      δ • Spatial.Bosons.weylUnitary (a • f) (numberDamping (r ^ 2) (numberDamping_square_parameter r hr)
        (Spatial.Bosons.weylUnitary (a • f) (exponentialVector g)))
    simp only [numberDamping_exponentialVector, Spatial.Bosons.weylUnitary_exponential, map_smul, smul_smul]
    have harg : r • (r • g + f) = r ^ 2 • (g + a • f) + a • f := by
      simp only [smul_add, smul_smul, add_assoc, ← add_smul]
      have ha : r ^ 2 * a + a = r := by
        dsimp only [a]
        field_simp
        ring
      rw [ha, pow_two]
    rw [harg]
    congr 1
    have hf : ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
    have hnorm : ‖a • f‖ ^ 2 = a ^ 2 * ‖f‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [Spatial.Bosons.weylCoefficient, hnorm, inner_add_right, inner_smul_left_eq_smul,
      inner_smul_right_eq_smul, hf]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.ofReal_eq_complex_ofReal, smul_eq_mul]
    have hc := dampedWeyl_coefficient_identity r (‖f‖ ^ 2) (⟪f, g⟫_ℂ)
    have hδ : δ = Complex.exp (-(((1 - r ^ 2) / (2 * (1 + r ^ 2)) * ‖f‖ ^ 2 : ℝ) : ℂ)) := by
      dsimp only [δ]
      rw [Complex.ofReal_exp, Complex.ofReal_neg]
    rw [hδ]
    dsimp only [a]
    convert hc using 1 <;> push_cast <;> ring
  exact congrArg (fun T : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace => T u) he

/-- The exact Gaussian norm bound for a symmetrically damped Weyl operator. -/
theorem numberDamping_weyl_norm_bound
    (r : ℝ) (hr : |r| ≤ 1) (f : Spatial.Bosons.OneBoson) (u : Spatial.Bosons.BosonicFockSpace) :
    ‖numberDamping r hr (Spatial.Bosons.weylUnitary f (numberDamping r hr u))‖ ≤
      Real.exp (-((1 - r ^ 2) / (2 * (1 + r ^ 2)) * ‖f‖ ^ 2)) * ‖u‖ := by
  rw [numberDamping_weyl_numberDamping, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), LinearIsometryEquiv.norm_map]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (numberDamping_norm_apply_le _ _ _).trans_eq (LinearIsometryEquiv.norm_map _ _)

/-- The damping commutes with the actual simultaneous Fock translation. -/
theorem numberDamping_fockTranslation {J : Type*} (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (r : ℝ) (hr : |r| ≤ 1) (y : Spatial.EuclideanSpace3) (u : Spatial.Bosons.BosonicFockSpace) :
    numberDamping r hr (fockTranslation b y u) = fockTranslation b y (numberDamping r hr u) := by
  apply lp.ext
  funext n
  simp only [numberDamping_sector, fockTranslation_sector, map_smul]

/-- A Gaussian bound for matrix coefficients with number-damped inputs. -/
theorem numberDamping_weyl_inner_bound
    (r : ℝ) (hr : |r| ≤ 1) (f : Spatial.Bosons.OneBoson) (u v : Spatial.Bosons.BosonicFockSpace) :
    ‖⟪numberDamping r hr u, Spatial.Bosons.weylUnitary f (numberDamping r hr v)⟫_ℂ‖ ≤
      Real.exp (-((1 - r ^ 2) / (2 * (1 + r ^ 2)) * ‖f‖ ^ 2)) * ‖u‖ * ‖v‖ := by
  rw [numberDamping_inner]
  calc
    _ ≤ ‖u‖ * ‖numberDamping r hr (Spatial.Bosons.weylUnitary f (numberDamping r hr v))‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (Real.exp (-((1 - r ^ 2) / (2 * (1 + r ^ 2)) * ‖f‖ ^ 2)) * ‖v‖) :=
      mul_le_mul_of_nonneg_left (numberDamping_weyl_norm_bound r hr f v) (norm_nonneg _)
    _ = _ := by ring

/-- The same Gaussian coefficient controls the physical translated Weyl
kernel, since number damping commutes with Fock translations. -/
theorem numberDamping_translated_weyl_inner_bound {J : Type*} (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson)
    (r : ℝ) (hr : |r| ≤ 1) (y : Spatial.EuclideanSpace3)
    (f : Spatial.Bosons.OneBoson) (u v : Spatial.Bosons.BosonicFockSpace) :
    ‖⟪numberDamping r hr u,
      fockTranslation b y (Spatial.Bosons.weylUnitary f (numberDamping r hr v))⟫_ℂ‖ ≤
      Real.exp (-((1 - r ^ 2) / (2 * (1 + r ^ 2)) * ‖f‖ ^ 2)) * ‖u‖ * ‖v‖ := by
  rw [numberDamping_inner, numberDamping_fockTranslation]
  calc
    _ ≤ ‖u‖ * ‖fockTranslation b y
        (numberDamping r hr (Spatial.Bosons.weylUnitary f (numberDamping r hr v)))‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (Real.exp (-((1 - r ^ 2) / (2 * (1 + r ^ 2)) * ‖f‖ ^ 2)) * ‖v‖) := by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left (numberDamping_weyl_norm_bound r hr f v) (norm_nonneg _)
    _ = _ := by ring

/-- Strict number damping supplies a strictly positive Gaussian rate. -/
theorem numberDampingGaussianCoefficient_pos {r : ℝ} (hr : |r| < 1) :
    0 < (1 - r ^ 2) / (2 * (1 + r ^ 2)) := by
  have hs : r ^ 2 < 1 := by nlinarith only [sq_abs r, mul_self_lt_mul_self (abs_nonneg r) hr]
  exact div_pos (sub_pos.mpr hs) (by positivity)

end Spatial.Bosons
