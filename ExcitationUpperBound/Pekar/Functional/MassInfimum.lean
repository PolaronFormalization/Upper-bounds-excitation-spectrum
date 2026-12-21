import ExcitationUpperBound.Pekar.Coercivity
import ExcitationUpperBound.Pekar.Functional.MassConstraint

/-! The source's constrained Pekar infima are genuine nonempty, bounded-below
real infima, proved using the exact existing functional and coercivity. -/
noncomputable section
open Set
namespace Spatial.Analysis

theorem bddBelow_pekarMassEnergy_values {m : ℝ} :
    BddBelow (pekarElectronEnergy '' {u : SobolevWeakSpace 1 |
      ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = m}) := by
  refine ⟨-(pekarCoercivityConstant ^ 2 / 4) * m ^ 3, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have h := pekarElectronEnergy_lower_bound u
  have hp : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 6 = m ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hu]
  simpa only [hp] using h

lemma pekarMassEnergy_le {u : SobolevWeakSpace 1} {m : ℝ}
    (hu : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = m) :
    pekarMassEnergy m ≤ pekarElectronEnergy u :=
  csInf_le bddBelow_pekarMassEnergy_values ⟨u, hu, rfl⟩

lemma le_pekarMassEnergy {m a : ℝ} (hm : 0 ≤ m)
    (ha : ∀ u : SobolevWeakSpace 1,
      ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = m → a ≤ pekarElectronEnergy u) :
    a ≤ pekarMassEnergy m := by
  apply le_csInf ((pekarMassConstraint_nonempty hm).image pekarElectronEnergy)
  rintro _ ⟨u, hu, rfl⟩
  exact ha u hu

lemma pekarMassEnergy_lower_bound {m : ℝ} (hm : 0 ≤ m) :
    -(pekarCoercivityConstant ^ 2 / 4) * m ^ 3 ≤ pekarMassEnergy m := by
  apply le_pekarMassEnergy hm
  intro u hu
  have h := pekarElectronEnergy_lower_bound u
  have hp : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 6 = m ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hu]
  simpa only [hp] using h

end Spatial.Analysis
