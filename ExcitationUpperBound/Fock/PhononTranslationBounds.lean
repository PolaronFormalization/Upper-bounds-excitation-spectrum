import StrongCoupling.Spatial.Fourier.PhononMomentum
import ExcitationUpperBound.Analysis.Translation.SpatialAxisOperatorNorm
import ExcitationUpperBound.Analysis.LpTranslations

/-! Quantitative translation bounds on the original maximal phonon
momentum domain. The Fourier-sector multiplier bounds are summed in the
actual physical Fock norm. -/

noncomputable section
open scoped InnerProductSpace BigOperators ENNReal

namespace Spatial.Bosons
open Spatial.Analysis
variable {J : Type*}

theorem phononTranslationSlope_norm_le (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (j : Fin 3)
    (u : (phononMomentum b j).domain) (t : ℝ) :
    ‖phononTranslationSlope b j t u.val‖ ≤ ‖phononMomentum b j u‖ := by
  have h : ‖fockPhysicalFourier b (phononTranslationSlope b j t u.val)‖ ≤
      ‖fockPhysicalFourier b (phononMomentum b j u)‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro n
    have hn := (phononTranslationSlope_sector_limit b j u n).2 t
    change ‖SpatialInteraction.physicalSector n
      (fockPhysicalFourier b (phononTranslationSlope b j t u.val) n)‖ ≤
      ‖SpatialInteraction.physicalSector n (fockPhysicalFourier b (phononMomentum b j u) n)‖ at hn
    simpa only [(SpatialInteraction.physicalSector n).norm_map] using hn
  simpa only [LinearIsometryEquiv.norm_map] using h

theorem fockTranslation_axis_norm_sub_le
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (j : Fin 3) (u : (phononMomentum b j).domain) (t : ℝ) :
    ‖fockTranslation b (t • momentumAxis j) u.val - u.val‖ ≤
      |t| * ‖phononMomentum b j u‖ := by
  by_cases ht : t = 0
  · simp [ht, fockTranslation_zero]
  have he : fockTranslation b (t • momentumAxis j) u.val - u.val =
      (t : ℂ) • phononTranslationSlope b j t u.val := by
    unfold phononTranslationSlope
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht), one_smul]
    rfl
  rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (phononTranslationSlope_norm_le b j u t) (abs_nonneg t)

/-- Full spatial translation is Lipschitz on the common original momentum
domain, with the sum of the three actual momentum norms. -/
theorem fockTranslation_momentum_norm_sub_le
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (u : Spatial.Bosons.BosonicFockSpace)
    (hu : ∀ j : Fin 3, u ∈ (phononMomentum b j).domain) (y : Spatial.EuclideanSpace3) :
    ‖fockTranslation b y u - u‖ ≤
      (∑ j : Fin 3, ‖phononMomentum b j ⟨u, hu j⟩‖) * ‖y‖ := by
  let g : Fin 3 → ℝ := fun j => ‖phononMomentum b j ⟨u, hu j⟩‖
  have haxis (j : Fin 3) (a : Spatial.EuclideanSpace3) (t : ℝ) :
      ‖fockTranslation b (a + t • momentumAxis j) u - fockTranslation b a u‖ ≤ g j * |t| := by
    rw [← fockTranslation_add, ← map_sub, LinearIsometryEquiv.norm_map]
    simpa only [g, mul_comm] using fockTranslation_axis_norm_sub_le b j ⟨u, hu j⟩ t
  let a₀ := y 0 • momentumAxis 0
  let a₁ := a₀ + y 1 • momentumAxis 1
  have he : a₁ + y 2 • momentumAxis 2 = y := by
    simpa only [a₁, a₀, Fin.sum_univ_three] using spatialAxis_expansion y
  have h₀ : ‖fockTranslation b a₀ u - u‖ ≤ g 0 * |y 0| := by
    simpa [a₀, fockTranslation_zero] using haxis 0 0 (y 0)
  have h₁ := haxis 1 a₀ (y 1)
  have h₂ := haxis 2 a₁ (y 2)
  rw [he] at h₂
  have ht₁ := norm_sub_le_norm_sub_add_norm_sub (fockTranslation b y u) (fockTranslation b a₁ u) u
  have ht₂ := norm_sub_le_norm_sub_add_norm_sub (fockTranslation b a₁ u) (fockTranslation b a₀ u) u
  have htotal : ‖fockTranslation b y u - u‖ ≤ g 0 * |y 0| + g 1 * |y 1| + g 2 * |y 2| := by
    change ‖fockTranslation b a₁ u - fockTranslation b a₀ u‖ ≤ _ at h₁
    linarith only [h₀, h₁, h₂, ht₁, ht₂]
  have hcoord (j : Fin 3) : g j * |y j| ≤ g j * ‖y‖ :=
    mul_le_mul_of_nonneg_left (spatialCoordinate_abs_le_norm y j) (norm_nonneg _)
  calc
    _ ≤ g 0 * |y 0| + g 1 * |y 1| + g 2 * |y 2| := htotal
    _ ≤ g 0 * ‖y‖ + g 1 * ‖y‖ + g 2 * ‖y‖ :=
      add_le_add (add_le_add (hcoord 0) (hcoord 1)) (hcoord 2)
    _ = _ := by rw [Fin.sum_univ_three]; dsimp only [g]; ring

end Spatial.Bosons
