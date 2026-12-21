import ExcitationUpperBound.Analysis.Potential.CoulombInverseIntegral
import ExcitationUpperBound.Analysis.Potential.CoulombFourierMoments
import ExcitationUpperBound.Analysis.Sobolev.SobolevDerivativeRepresentatives

/-! Classical regularity of the actual Coulomb potential from its integrable
Fourier moments. This does not assert that the Coulomb potential belongs to L². -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

/-- The Coulomb potential of an actual weak Sobolev density has the classical
derivatives guaranteed by its admitted Fourier moments. -/
theorem coulombPotential_contDiff_of_sobolev {m : ℕ} (g : SobolevWeakSpace m)
    (h1 : Integrable (g.val (SobolevMultiIndex.zero m)) volume)
    (h3 : MemLp (g.val (SobolevMultiIndex.zero m)) 3 volume) :
    ContDiff ℝ m (coulombPotential (g.val (SobolevMultiIndex.zero m))) := by
  let ρ : Spatial.EuclideanSpace3 → ℂ := g.val (SobolevMultiIndex.zero m)
  let w : Spatial.EuclideanSpace3 → ℂ :=
    fun k => ((‖k‖⁻¹) ^ 2 : ℝ) • physicalFourierIntegral ρ k
  have hm : ∀ j : ℕ, j ≤ m → Integrable (fun k => ‖k‖ ^ j * ‖w k‖) volume := by
    intro j hj
    exact integrable_coulombFourier_norm_moment hj g h1
  have hreg : ContDiff ℝ m (physicalFourierInvIntegral w) :=
    physicalFourierInvIntegral_contDiff m w hm
  have he : coulombPotential ρ = fun x => (4 * Real.pi : ℝ) •
      physicalFourierInvIntegral w x := by
    funext x
    exact coulombPotential_eq_fourierInvIntegral ρ h1 (Lp.memLp _) h3 x
  rw [he]
  exact hreg.const_smul (4 * Real.pi : ℝ)

end Spatial.Analysis
