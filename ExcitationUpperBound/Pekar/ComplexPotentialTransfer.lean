import ExcitationUpperBound.Pekar.ModulusMinimizer
import ExcitationUpperBound.Pekar.Minimizers.MinimizerAllSobolev
import ExcitationUpperBound.Pekar.PotentialAllOrder
import ExcitationUpperBound.Pekar.HighOrderPotentialBounds

/-! Smoothness and bounded derivatives of the original complex minimizer's
potential, transferred through its actual real modulus minimizer. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace Spatial.Analysis

lemma pekarCoulombPotential_eq_of_density_ae {u v : SobolevWeakSpace 1}
    (he : sobolevCoulombDensity u =ᵐ[volume] sobolevCoulombDensity v) :
    pekarCoulombPotential u = pekarCoulombPotential v := by
  funext x
  unfold pekarCoulombPotential
  apply congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℂ) * z)
  unfold coulombPotential
  apply integral_congr_ae
  filter_upwards [he] with y hy
  change (‖x - y‖⁻¹ : ℂ) * (sobolevCoulombDensity u y : ℂ) =
    (‖x - y‖⁻¹ : ℂ) * (sobolevCoulombDensity v y : ℂ)
  rw [hy]

/-- The real nonnegative modulus minimizer has exactly the same original
Coulomb potential at every point as the complex minimizer. -/
theorem exists_pekar_modulus_minimizer_same_potential (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    ∃ v : SobolevRealWeakSpace 1,
      v.val (SobolevMultiIndex.zero 1) =ᵐ[volume]
        (fun x => (‖u.val (SobolevMultiIndex.zero 1) x‖ : ℂ)) ∧
      (∀ᵐ x ∂volume, 0 ≤ (v.val (SobolevMultiIndex.zero 1) x).re) ∧
      ‖v.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 ∧
      pekarElectronEnergy (SobolevRealWeakSpace.toComplex v) = pekarMassEnergy 1 ∧
      pekarCoulombPotential u = pekarCoulombPotential (SobolevRealWeakSpace.toComplex v) := by
  obtain ⟨v, hv, hpos, hm, he, _⟩ := exists_pekar_modulus_minimizer u hmass henergy
  refine ⟨v, hv, hpos, hm, he.trans henergy, ?_⟩
  apply pekarCoulombPotential_eq_of_density_ae
  filter_upwards [hv] with x hx
  change ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ 2 =
    ‖v.val (SobolevMultiIndex.zero 1) x‖ ^ 2
  rw [hx, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

/-- The actual potential of every normalized complex minimizer is smooth;
no reality or phase regularity of that electron is assumed. -/
theorem pekar_minimizer_potential_contDiff_infty (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    ContDiff ℝ ∞ (pekarCoulombPotential u) := by
  obtain ⟨v, _, _, hm, he, hpot⟩ :=
    exists_pekar_modulus_minimizer_same_potential u hmass henergy
  rw [hpot]
  exact pekarCoulombPotential_contDiff_infty_of_allSobolev
    (SobolevRealWeakSpace.toComplex v) (SobolevRealWeakSpace.coordinate_ae_real v (SobolevMultiIndex.zero 1))
    (exists_pekar_minimizer_all_sobolev (SobolevRealWeakSpace.toComplex v) hm he
      (SobolevRealWeakSpace.coordinate_ae_real v (SobolevMultiIndex.zero 1)))

/-- Every finite admitted family of derivatives of the original potential
is bounded pointwise, also for complex minimizers. -/
theorem exists_pekar_complex_minimizer_potential_derivative_bounds
    (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : SobolevMultiIndex m → ℝ, (∀ γ, 0 ≤ C γ) ∧
      ∀ (γ : SobolevMultiIndex m) (x : Spatial.EuclideanSpace3),
        ‖sobolevCoefficientDerivative γ (pekarCoulombPotential u) x‖ ≤ C γ := by
  obtain ⟨v, _, _, hvMass, hvEnergy, hpot⟩ :=
    exists_pekar_modulus_minimizer_same_potential u hmass henergy
  have hvReal := SobolevRealWeakSpace.coordinate_ae_real v (SobolevMultiIndex.zero 1)
  obtain ⟨w, hw⟩ := exists_pekar_minimizer_all_sobolev
    (SobolevRealWeakSpace.toComplex v) hvMass hvEnergy hvReal m
  rw [hpot]
  exact exists_pekarHighOrderPotential_derivative_bounds hm
    (SobolevRealWeakSpace.toComplex v) w hw hvReal

end Spatial.Analysis
