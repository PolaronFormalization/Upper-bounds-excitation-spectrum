import ExcitationUpperBound.Pekar.EulerEquation
import ExcitationUpperBound.Pekar.EllipticTesting
import ExcitationUpperBound.Analysis.Potential.YukawaInverse

/-! The actual Pekar Euler solution is the already constructed Yukawa inverse.
The first H² gain and continuous ordinary integral use the same original L² class. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem pekar_minimizer_weakLaplacianEquation (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    WeakLaplacianEquation (-3 * pekarMassEnergy 1)
      (u.val (SobolevMultiIndex.zero 1)) (pekarPotentialElectron u) := by
  apply weakLaplacianEquation_of_sobolev_gradient (-3 * pekarMassEnergy 1) u (pekarPotentialElectron u)
  intro φ
  have he := pekar_minimizer_weak_euler u hmass henergy (compactTestToSobolev 1 φ)
  rw [compactTestToSobolev_zeroth] at he
  have hcoeff : ((-3 * pekarMassEnergy 1 : ℝ) : ℂ) =
      -((3 * pekarMassEnergy 1 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcoeff]
  linear_combination he

/-- Equality of the actual original L² class with the genuine Yukawa inverse. -/
theorem pekar_minimizer_eq_yukawaInverse (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    u.val (SobolevMultiIndex.zero 1) =
      yukawaInverse (-3 * pekarMassEnergy 1) pekar_multiplier_mu_pos (pekarPotentialElectron u) :=
  yukawaInverse_unique _ pekar_multiplier_mu_pos _ _
    (pekar_minimizer_weakLaplacianEquation u hmass henergy)

/-- The existing graph of order two contains the same actual electron class. -/
theorem exists_pekar_minimizer_sobolev_two (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    ∃ v : SobolevWeakSpace 2,
      v.val (SobolevMultiIndex.zero 2) = u.val (SobolevMultiIndex.zero 1) := by
  obtain ⟨v, hv⟩ := yukawaInverse_mem_sobolev (-3 * pekarMassEnergy 1)
    pekar_multiplier_mu_pos (pekarPotentialElectron u)
  exact ⟨v, hv.trans (pekar_minimizer_eq_yukawaInverse u hmass henergy).symm⟩

theorem pekar_minimizer_yukawa_ae (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    u.val (SobolevMultiIndex.zero 1) =ᵐ[volume]
      yukawaConvolution (-3 * pekarMassEnergy 1) (pekarPotentialElectron u) := by
  rw [pekar_minimizer_eq_yukawaInverse u hmass henergy]
  exact yukawaInverse_ae_integral _ pekar_multiplier_mu_pos _

lemma continuous_pekar_minimizer_yukawa (u : SobolevWeakSpace 1) :
    Continuous (yukawaConvolution (-3 * pekarMassEnergy 1) (pekarPotentialElectron u)) :=
  continuous_yukawaConvolution pekar_multiplier_mu_pos (Lp.memLp _)

lemma integrable_pekar_minimizer_yukawa_integrand (u : SobolevWeakSpace 1)
    (x : Spatial.EuclideanSpace3) :
    Integrable (fun y => (yukawaKernel (-3 * pekarMassEnergy 1) (x - y) : ℂ) *
      pekarPotentialElectron u y) volume :=
  integrable_yukawaConvolution pekar_multiplier_mu_pos (Lp.memLp _) x

end Spatial.Analysis
