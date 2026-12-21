import ExcitationUpperBound.Pekar.HighOrderPotentialRegularity

/-! One original Pekar Coulomb potential is smooth once the same electron
class belongs to every finite Sobolev graph. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

theorem pekarCoulombPotential_contDiff_infty_of_allSobolev
    (u : SobolevWeakSpace 1)
    (hu : ∀ᵐ x ∂volume, (u.val (SobolevMultiIndex.zero 1) x).im = 0)
    (hall : ∀ m : ℕ, ∃ v : SobolevWeakSpace m,
      v.val (SobolevMultiIndex.zero m) = u.val (SobolevMultiIndex.zero 1)) :
    ContDiff ℝ ∞ (pekarCoulombPotential u) := by
  apply contDiff_iff_forall_nat_le.mpr
  intro m _
  obtain ⟨v, hv⟩ := hall (m + 2)
  have hm : 2 ≤ m + 2 := by omega
  exact (pekarCoulombPotential_contDiff_of_highOrder hm u v hv hu).of_le
    (by exact_mod_cast (Nat.le_add_right m 2))

end Spatial.Analysis
