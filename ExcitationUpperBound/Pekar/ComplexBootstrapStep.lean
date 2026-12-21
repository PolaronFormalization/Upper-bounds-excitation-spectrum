import ExcitationUpperBound.Pekar.ComplexPotentialTransfer
import ExcitationUpperBound.Pekar.BootstrapGain
import ExcitationUpperBound.Analysis.FiniteSobolevMultiplication

/-! Elliptic gain for the original complex electron using its verified
smooth modulus-invariant potential. No phase regularity is assumed. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace Spatial.Analysis

theorem pekar_complex_minimizer_bootstrap_step {m : ℕ} (hm : 2 ≤ m)
    (u : SobolevWeakSpace 1) (v : SobolevWeakSpace m)
    (hv : v.val (SobolevMultiIndex.zero m) = u.val (SobolevMultiIndex.zero 1))
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) :
    ∃ w : SobolevWeakSpace (m + 2),
      w.val (SobolevMultiIndex.zero (m + 2)) = u.val (SobolevMultiIndex.zero 1) := by
  obtain ⟨C, _, hCpoint⟩ :=
    exists_pekar_complex_minimizer_potential_derivative_bounds u hmass henergy m hm
  have hb : ContDiff ℝ m (pekarCoulombPotential u) :=
    (pekar_minimizer_potential_contDiff_infty u hmass henergy).of_le (by simp)
  have hC : ∀ γ, ∀ᵐ x ∂volume,
      ‖sobolevCoefficientDerivative γ (pekarCoulombPotential u) x‖ ≤ C γ :=
    fun γ => Eventually.of_forall (hCpoint γ)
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
