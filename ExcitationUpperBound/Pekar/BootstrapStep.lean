import ExcitationUpperBound.Pekar.BootstrapGain
import ExcitationUpperBound.Pekar.HighOrderPotentialRegularity
import ExcitationUpperBound.Pekar.HighOrderPotentialBounds
import ExcitationUpperBound.Analysis.FiniteSobolevMultiplication

/-! One genuine two-order Pekar bootstrap step on the original electron class.
The coefficient has only C^m regularity at this stage. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem pekar_minimizer_bootstrap_step {m : ℕ} (hm : 2 ≤ m)
    (u : SobolevWeakSpace 1) (v : SobolevWeakSpace m)
    (hv : v.val (SobolevMultiIndex.zero m) = u.val (SobolevMultiIndex.zero 1))
    (hu : ∀ᵐ x ∂volume, (u.val (SobolevMultiIndex.zero 1) x).im = 0)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    ∃ w : SobolevWeakSpace (m + 2),
      w.val (SobolevMultiIndex.zero (m + 2)) = u.val (SobolevMultiIndex.zero 1) := by
  obtain ⟨C, _, hC⟩ := exists_pekarHighOrderPotential_ae_derivative_bounds hm u v hv hu
  let hb := pekarCoulombPotential_contDiff_of_highOrder hm u v hv hu
  let f := finiteSobolevMultiplication (pekarCoulombPotential u) hb C hC v
  have hf : f.val (SobolevMultiIndex.zero m) = pekarPotentialElectron u := by
    apply Lp.ext
    have he := finiteSobolevMultiplication_zeroth_ae
      (pekarCoulombPotential u) hb C hC v
    have hp := pekarPotentialMul_ae u (u.val (SobolevMultiIndex.zero 1))
    filter_upwards [he, hp] with x heq hpq
    change f.val (SobolevMultiIndex.zero m) x = pekarPotentialElectron u x
    rw [heq]
    change pekarCoulombPotential u x * v.val (SobolevMultiIndex.zero m) x =
      pekarPotentialMul u (u.val (SobolevMultiIndex.zero 1)) x
    rw [hpq]
    exact congrArg (fun z : ℂ => pekarCoulombPotential u x * z)
      (congrArg (fun z : Spatial.OnePhonon => z x) hv)
  exact pekar_minimizer_bootstrap_gain u hmass henergy f hf

end Spatial.Analysis
