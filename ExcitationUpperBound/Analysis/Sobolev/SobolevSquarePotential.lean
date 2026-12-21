import ExcitationUpperBound.Analysis.Sobolev.SobolevProductIntegrable
import ExcitationUpperBound.Analysis.Potential.CoulombDerivativeBounds

/-! The first concrete Pekar bootstrap application: an H^m electron square
has a classical C^m Coulomb potential. The square is the actual H^m product. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

theorem sobolevSquare_coulombPotential_contDiff {m : ℕ} (hm : 2 ≤ m)
    (u : SobolevWeakSpace m) :
    ContDiff ℝ m (coulombPotential
      ((sobolevProduct hm u u).val (SobolevMultiIndex.zero m))) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hm
  have hr' : m = r + 2 := by omega
  clear hr
  subst m
  let ρ := sobolevProduct hm u u
  have h1 : Integrable (ρ.val (SobolevMultiIndex.zero (r + 2))) volume :=
    sobolevProduct_integrable hm u u
  have h3 : MemLp (ρ.val (SobolevMultiIndex.zero (r + 2))) 3 volume :=
    sobolevHighOrder_memLp_three ρ
  exact coulombPotential_contDiff_of_sobolev ρ h1 h3

end Spatial.Analysis
