import ExcitationUpperBound.Pekar.Electron.ElectronFormNonnegative
import ExcitationUpperBound.Pekar.ClassicalKineticEnergy
import ExcitationUpperBound.Analysis.CompactTestMultipliers
import ExcitationUpperBound.Analysis.CompactTestProfiles
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The local compact-test identity underlying the actual electron
 ground-state transform. No spectral gap or form nullspace is assumed. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis

private lemma groundState_directional_identity
    {r : Spatial.EuclideanSpace3 → ℝ} {q : Spatial.EuclideanSpace3 → ℂ}
    {x : Spatial.EuclideanSpace3} (hr : DifferentiableAt ℝ r x)
    (hq : DifferentiableAt ℝ q x) (v : Spatial.EuclideanSpace3) :
    ‖fderiv ℝ (fun y => r y • q y) x v‖ ^ 2 -
        (fderiv ℝ r x v) * fderiv ℝ (fun y => r y * ‖q y‖ ^ 2) x v =
      (r x) ^ 2 * ‖fderiv ℝ q x v‖ ^ 2 := by
  have hn := hq.hasFDerivAt.norm_sq
  have hev := congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℝ => L v) hn.fderiv
  have hnorm : fderiv ℝ (fun y => ‖q y‖ ^ 2) x v = 2 * ⟪q x, fderiv ℝ q x v⟫_ℝ := by
    simpa only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, two_smul, two_mul] using hev
  rw [fderiv_fun_smul hr hq, fderiv_fun_mul hr hn.differentiableAt]
  change ‖r x • fderiv ℝ q x v + (fderiv ℝ r x v) • q x‖ ^ 2 -
    (fderiv ℝ r x v) * (r x * fderiv ℝ (fun y => ‖q y‖ ^ 2) x v +
      ‖q x‖ ^ 2 * fderiv ℝ r x v) = _
  rw [hnorm, norm_add_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  rw [real_inner_comm (fderiv ℝ q x v) (q x)]
  ring

namespace CompactSchwartzTest

/-- The literal compact trial ψq for a smooth real weight ψ. -/
def groundStateProduct (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r)
    (q : CompactSchwartzTest) : CompactSchwartzTest :=
  mulSmooth (fun x => (r x : ℂ)) (Complex.ofRealCLM.contDiff.comp hr) q

/-- The compact real-valued Euler test ψ|q|². -/
def groundStateEulerTest (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r)
    (q : CompactSchwartzTest) : CompactSchwartzTest :=
  ofRealFunction (fun x => r x * ‖q.val x‖ ^ 2)
    (hr.mul ((contDiff_norm_sq ℂ).comp (q.val.smooth (⊤ : ℕ∞))))
    ((q.property.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)).mul_left)

@[simp] lemma groundStateProduct_apply (r : Spatial.EuclideanSpace3 → ℝ)
    (hr : ContDiff ℝ ∞ r) (q : CompactSchwartzTest) (x : Spatial.EuclideanSpace3) :
    (groundStateProduct r hr q).val x = r x • q.val x := by
  change (r x : ℂ) * q.val x = r x • q.val x
  rw [Complex.real_smul]

@[simp] lemma groundStateEulerTest_apply (r : Spatial.EuclideanSpace3 → ℝ)
    (hr : ContDiff ℝ ∞ r) (q : CompactSchwartzTest) (x : Spatial.EuclideanSpace3) :
    (groundStateEulerTest r hr q).val x = ((r x * ‖q.val x‖ ^ 2 : ℝ) : ℂ) := rfl

end CompactSchwartzTest

/-- The exact local compact ground-state identity, with the canonical
coordinate derivatives on both the trial and the Euler test. -/
theorem compact_groundState_directional_identity
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r)
    (q : CompactSchwartzTest) (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    ‖(CompactSchwartzTest.coordinateDerivative j (CompactSchwartzTest.groundStateProduct r hr q)).val x‖ ^ 2 -
      (fderiv ℝ r x (momentumAxis j)) *
        ((CompactSchwartzTest.coordinateDerivative j (CompactSchwartzTest.groundStateEulerTest r hr q)).val x).re =
      (r x) ^ 2 * ‖(CompactSchwartzTest.coordinateDerivative j q).val x‖ ^ 2 := by
  let e := fun y => r y * ‖q.val y‖ ^ 2
  have he : ContDiff ℝ ∞ e := hr.mul ((contDiff_norm_sq ℂ).comp (q.val.smooth (⊤ : ℕ∞)))
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x
    ((he.differentiable (by simp) x).hasFDerivAt)
  have hde := congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℂ => L (momentumAxis j)) hd.fderiv
  have hp : ((CompactSchwartzTest.groundStateProduct r hr q).val : Spatial.EuclideanSpace3 → ℂ) =
      (fun y => r y • q.val y) := funext (CompactSchwartzTest.groundStateProduct_apply r hr q)
  have heta : ((CompactSchwartzTest.groundStateEulerTest r hr q).val : Spatial.EuclideanSpace3 → ℂ) =
      (fun y => (e y : ℂ)) := rfl
  simp only [ContinuousLinearMap.comp_apply, Function.comp_def, Complex.ofRealCLM_apply] at hde
  rw [CompactSchwartzTest.coordinateDerivative_apply, hp,
    CompactSchwartzTest.coordinateDerivative_apply, heta,
    CompactSchwartzTest.coordinateDerivative_apply, hde, Complex.ofReal_re]
  exact groundState_directional_identity (hr.differentiable (by simp) x)
    q.val.differentiableAt (momentumAxis j)

end Spatial.Analysis
