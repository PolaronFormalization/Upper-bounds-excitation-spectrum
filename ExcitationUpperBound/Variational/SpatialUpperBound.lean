import ExcitationUpperBound.Energy.CorrectedNumerator
import ExcitationUpperBound.Variational.MinMax

/-!
# Parabolic upper bound in spatial coordinates

The trial space for occupation index `n` has dimension `n + 1`. Its two Hilbert
bases enter only through the representation of the form and trial states.
`ExcitationUpperBound.Main` removes both parameters using the Fourier isometry.
-/

noncomputable section

set_option autoImplicit false

namespace Spatial

open Bosons Analysis

variable {I J : Type*} [Countable I]

/-- Insert the corrected numerator estimate in the variational bound.
The constants are uniform on the physical momentum ball. -/
theorem spatial_minMax_upper_bound
    (b : HilbertBasis J ℂ Spatial.Bosons.OneBoson) (bF : HilbertBasis I ℂ Spatial.Bosons.BosonicFockSpace)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ, 1 ≤ A ∧
      ∀ (α : ℝ) (hα : 1 ≤ α), A ≤ α → ∀ P : Spatial.EuclideanSpace3,
        ‖P‖ ≤ Real.sqrt (2 * landauPekarMass) * α →
        SpatialVariational.minmaxValue (fiberHamiltonianForm b α hα P) (n + 1) ≤
          parabolicEnergy n α P + C * α ^ (-5 / 2 + ε) := by
  obtain ⟨C, hC, h⟩ := correctedNumerator_bound (I := I) b n
    (parabolicErrorExponent_bounds hε).1
  apply minMax_upper_bound_of_correctedNumerator b bF n hε
  refine ⟨C, hC, 1, le_rfl, ?_⟩
  intro α hα _ εfrequency _ a P hP v
  exact h bF α hα εfrequency (α ^ (-1 / 2 : ℝ)) a v P hP

end Spatial
