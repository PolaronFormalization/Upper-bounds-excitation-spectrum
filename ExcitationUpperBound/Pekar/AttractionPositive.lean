import ExcitationUpperBound.Pekar.Functional.Functional
import ExcitationUpperBound.Analysis.Potential.CoulombPotentialPositivity

/-! The source's strict attraction for a nonzero test follows from existing
Coulomb positivity; no new injectivity theory for the Riesz operator is needed. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

theorem pekarDensityField_norm_sq_pos (u : SobolevWeakSpace 1) (hu : u ≠ 0) :
    0 < ‖pekarDensityField u‖ ^ 2 := by
  let ρ := sobolevCoulombDensity u
  have h1 := sobolevCoulombDensity_memLp_one u
  have h3 := sobolevCoulombDensity_memLp_three u
  have hρ : ∀ᵐ x ∂volume, 0 ≤ ρ x :=
    Eventually.of_forall (sobolevCoulombDensity_nonneg u)
  have hne : ¬ ρ =ᵐ[volume] 0 := by
    intro hz
    have hzero : u.val (SobolevMultiIndex.zero 1) = 0 := by
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      filter_upwards [hz] with x hx
      have hn : ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ 2 = 0 := hx
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
    exact hu (sobolevWeakSpace_zero_of_zeroth_zero u hzero)
  have hp (x : Spatial.EuclideanSpace3) : 0 < ∫ y, ‖x - y‖⁻¹ * ρ y := by
    have h := coulombPotential_ofReal_re_pos h1 h3 hρ hne x
    rw [coulombPotential_ofReal, Complex.ofReal_re] at h
    exact h
  have hi : Integrable (fun x => (∫ y, ‖x - y‖⁻¹ * ρ y) * ρ x) volume :=
    (integrable_realCoulombPairing_outer h1 h1 h3).congr
      (Eventually.of_forall (fun x => mul_comm _ _))
  have hq : 0 < realCoulombPairing ρ ρ := by
    calc
      0 < ∫ x, (∫ y, ‖x - y‖⁻¹ * ρ y) * ρ x :=
        integral_pos_of_ae_pos_mul (Eventually.of_forall hp) hρ hne hi
      _ = realCoulombPairing ρ ρ :=
        integral_congr_ae (Eventually.of_forall (fun x => mul_comm _ _))
  change 0 < ‖rieszRealDensityValue ρ h1 h3‖ ^ 2
  rw [rieszRealDensityValue_norm_sq]
  exact mul_pos (by positivity) hq

end Spatial.Analysis
