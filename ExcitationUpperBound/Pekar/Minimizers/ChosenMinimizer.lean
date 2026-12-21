import ExcitationUpperBound.Pekar.ConstantPhaseConclusion
import ExcitationUpperBound.Pekar.Minimizers.MinimizerCompactness
import ExcitationUpperBound.Pekar.Orbit.OrbitInvariance
import StrongCoupling.Classical.Minimizers.Centered
import ExcitationUpperBound.PekarEnergy

/-!
# The shared reference minimizer

Use the positive real minimizer of the strong-coupling theory. The energy
identity identifies the Yukawa parameter in the continuous representative,
so positivity transfers pointwise.
-/

noncomputable section
namespace Spatial.Analysis

/-- The trial functions start from the same reference electron as the lower bound. -/
def pekarChosenRealMinimizer : SobolevRealWeakSpace 1 :=
  StrongCoupling.Pekar.referenceMinimizer

theorem pekarChosenRealMinimizer_mass :
    ‖pekarChosenRealMinimizer.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 :=
  StrongCoupling.Pekar.referenceMinimizer_mass

theorem pekarChosenRealMinimizer_energy :
    pekarElectronEnergy (SobolevRealWeakSpace.toComplex pekarChosenRealMinimizer) =
      pekarMassEnergy 1 :=
  (ExcitationUpperBound.electronEnergy_eq _).trans
    (StrongCoupling.Pekar.referenceMinimizer_energy.trans
      (ExcitationUpperBound.massEnergy_eq 1).symm)

/-- Both representatives use the Yukawa kernel at the same multiplier. -/
theorem pekarMinimizerRepresentative_eq (u : SobolevWeakSpace 1) :
    pekarMinimizerRepresentative u = StrongCoupling.Pekar.minimizerRepresentative u :=
  congrArg (fun e : ℝ => yukawaConvolution (-3 * e) (pekarPotentialElectron u))
    (ExcitationUpperBound.massEnergy_eq 1)

theorem pekarChosenRealMinimizer_pos (x : Spatial.EuclideanSpace3) :
    0 < (pekarMinimizerRepresentative
      (SobolevRealWeakSpace.toComplex pekarChosenRealMinimizer) x).re := by
  rw [pekarMinimizerRepresentative_eq]
  exact StrongCoupling.Pekar.referenceMinimizer_pos x

end Spatial.Analysis
