import ExcitationUpperBound.Pekar.HighOrderDensityIdentification
import ExcitationUpperBound.Analysis.Potential.CoulombDerivativeBounds
import ExcitationUpperBound.Analysis.Sobolev.SobolevCoefficientDerivatives

/-! Finite-order bounded coefficients of the actual Pekar potential.
No C-infinity hypothesis is imposed. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace Spatial.Analysis

private lemma coordinateWordDerivative_complex_const_mul (w : List (Fin 3))
    (c : ℂ) (f : Spatial.EuclideanSpace3 → ℂ) :
    coordinateWordDerivative w (fun x => c * f x) =
      (fun x => c * coordinateWordDerivative w f x) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    change (fun x => fderiv ℝ
      (coordinateWordDerivative w (fun y => c * f y)) x (momentumAxis j)) = _
    rw [ih]
    funext x
    change fderiv ℝ (c • coordinateWordDerivative w f) x (momentumAxis j) = _
    rw [fderiv_const_smul_field]
    rfl

/-- Actual pointwise bounds for every admitted coefficient derivative. These
supply the AE bounds of the finite-order Sobolev multiplier directly. -/
theorem exists_pekarHighOrderPotential_derivative_bounds {m : ℕ} (hm : 2 ≤ m)
    (u : SobolevWeakSpace 1) (v : SobolevWeakSpace m)
    (hv : v.val (SobolevMultiIndex.zero m) = u.val (SobolevMultiIndex.zero 1))
    (hu : ∀ᵐ x ∂volume, (u.val (SobolevMultiIndex.zero 1) x).im = 0) :
    ∃ C : SobolevMultiIndex m → ℝ, (∀ γ, 0 ≤ C γ) ∧
      ∀ (γ : SobolevMultiIndex m) (x : Spatial.EuclideanSpace3),
        ‖sobolevCoefficientDerivative γ (pekarCoulombPotential u) x‖ ≤ C γ := by
  let ρ := sobolevProduct hm v v
  have hρ : ρ.val (SobolevMultiIndex.zero m) =ᵐ[volume]
      (fun x => (sobolevCoulombDensity u x : ℂ)) :=
    sobolevProduct_square_eq_coulombDensity hm u v hv hu
  have h1 : Integrable (ρ.val (SobolevMultiIndex.zero m)) volume := by
    have hd : MemLp (fun x => (sobolevCoulombDensity u x : ℂ)) 1 volume :=
      (sobolevCoulombDensity_memLp_one u).ofReal
    exact (memLp_one_iff_integrable.mp hd).congr hρ.symm
  have h3 : MemLp (ρ.val (SobolevMultiIndex.zero m)) 3 volume :=
    (memLp_congr_ae hρ.symm).mp ((sobolevCoulombDensity_memLp_three u).ofReal)
  obtain ⟨B, hB, hb⟩ := exists_coulombPotential_derivative_bound m
  let c : ℂ := 1 / (2 * Real.pi)
  let N := (∫ x, ‖ρ.val (SobolevMultiIndex.zero m) x‖) + ‖ρ‖
  have hN : 0 ≤ N := add_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (norm_nonneg _)
  refine ⟨fun _ => ‖c‖ * (B * N), fun _ => mul_nonneg (norm_nonneg _) (mul_nonneg hB hN), ?_⟩
  intro γ x
  have he : pekarCoulombPotential u =
      (fun y => c * coulombPotential (ρ.val (SobolevMultiIndex.zero m)) y) := by
    funext y
    exact pekarCoulombPotential_eq_highOrder_square hm u v hv hu y
  unfold sobolevCoefficientDerivative
  rw [he, coordinateWordDerivative_complex_const_mul]
  change ‖c * coordinateWordDerivative γ.word
    (coulombPotential (ρ.val (SobolevMultiIndex.zero m))) x‖ ≤ ‖c‖ * (B * N)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb ρ h1 h3 γ x) (norm_nonneg c)

/-- The exact multiplier-facing AE version of the pointwise certificate. -/
theorem exists_pekarHighOrderPotential_ae_derivative_bounds {m : ℕ} (hm : 2 ≤ m)
    (u : SobolevWeakSpace 1) (v : SobolevWeakSpace m)
    (hv : v.val (SobolevMultiIndex.zero m) = u.val (SobolevMultiIndex.zero 1))
    (hu : ∀ᵐ x ∂volume, (u.val (SobolevMultiIndex.zero 1) x).im = 0) :
    ∃ C : SobolevMultiIndex m → ℝ, (∀ γ, 0 ≤ C γ) ∧
      ∀ γ, ∀ᵐ x ∂volume,
        ‖sobolevCoefficientDerivative γ (pekarCoulombPotential u) x‖ ≤ C γ := by
  obtain ⟨C, hC, hc⟩ := exists_pekarHighOrderPotential_derivative_bounds hm u v hv hu
  exact ⟨C, hC, fun γ => Eventually.of_forall (hc γ)⟩

end Spatial.Analysis
