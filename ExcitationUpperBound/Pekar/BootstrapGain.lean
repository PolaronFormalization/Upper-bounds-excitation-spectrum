import ExcitationUpperBound.Pekar.YukawaIdentification
import ExcitationUpperBound.Analysis.Sobolev.SobolevFourierResolventGain

/-! The exact elliptic gain once the actual Pekar right-hand side has been
placed in the finite weak Sobolev graph. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem pekar_minimizer_bootstrap_gain (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    {m : ℕ} (f : SobolevWeakSpace m)
    (hf : f.val (SobolevMultiIndex.zero m) = pekarPotentialElectron u) :
    ∃ g : SobolevWeakSpace (m + 2),
      g.val (SobolevMultiIndex.zero (m + 2)) = u.val (SobolevMultiIndex.zero 1) := by
  have hu := pekar_minimizer_eq_yukawaInverse u hmass henergy
  have heq := yukawaInverse_fourier_equation (-3 * pekarMassEnergy 1)
    pekar_multiplier_mu_pos (pekarPotentialElectron u)
  rw [← hu, ← hf] at heq
  obtain ⟨g, hg, _⟩ := exists_sobolevWeakSpace_of_fourier_resolvent
    (-3 * pekarMassEnergy 1) pekar_multiplier_mu_pos
    (u.val (SobolevMultiIndex.zero 1)) f heq
  exact ⟨g, hg⟩

end Spatial.Analysis
