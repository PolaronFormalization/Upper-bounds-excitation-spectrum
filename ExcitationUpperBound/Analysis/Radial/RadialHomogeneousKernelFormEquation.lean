import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelRealForm
import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelWeakTriviality
import ExcitationUpperBound.Analysis.Radial.OddSobolevCore

/-! Vanishing of the literal real H¹ form implies the actual complex
compact-test weak equation; no extra weak-equation hypothesis is added. -/
noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

private lemma compact_real_imag_decomposition (φ : CompactSchwartzTest) :
    φ = CompactSchwartzTest.add
      (CompactSchwartzTest.ofRealFunction (fun x => (φ.val x).re)
        (Complex.reCLM.contDiff.comp (φ.val.smooth (⊤ : ℕ∞)))
        (φ.property.comp_left (g := Complex.re) (by simp)))
      (CompactSchwartzTest.smul Complex.I
        (CompactSchwartzTest.ofRealFunction (fun x => (φ.val x).im)
          (Complex.imCLM.contDiff.comp (φ.val.smooth (⊤ : ℕ∞)))
          (φ.property.comp_left (g := Complex.im) (by simp)))) := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  simp only [CompactSchwartzTest.add_apply, CompactSchwartzTest.smul_apply,
    CompactSchwartzTest.ofRealFunction_apply]
  change φ.val x = ((φ.val x).re : ℂ) + Complex.I * ((φ.val x).im : ℂ)
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- The blueprint real-form nullspace yields the genuine original weak equation. -/
theorem weakLaplacianEquation_of_unitLinearizedRealForm_null
    (h : SobolevRealWeakSpace 1)
    (hnull : ∀ k : SobolevRealWeakSpace 1, unitLinearizedRealForm h k = 0) :
    WeakLaplacianEquation 1
      ((SobolevRealWeakSpace.toComplex h).val (SobolevMultiIndex.zero 1))
      (pekarUnitLinearizedSource (SobolevRealWeakSpace.toComplex h)) := by
  apply weakLaplacianEquation_of_sobolev_gradient
  intro φ
  let f : Spatial.EuclideanSpace3 → ℝ := fun x => (φ.val x).re
  let g : Spatial.EuclideanSpace3 → ℝ := fun x => (φ.val x).im
  have hf : ContDiff ℝ ∞ f := Complex.reCLM.contDiff.comp (φ.val.smooth (⊤ : ℕ∞))
  have hg : ContDiff ℝ ∞ g := Complex.imCLM.contDiff.comp (φ.val.smooth (⊤ : ℕ∞))
  have hfc : HasCompactSupport f := φ.property.comp_left (g := Complex.re) (by simp)
  have hgc : HasCompactSupport g := φ.property.comp_left (g := Complex.im) (by simp)
  let kf := realCompactTestToSobolev f hf hfc
  let kg := realCompactTestToSobolev g hg hgc
  have hR := unitLinearizedTestPairing_eq_zero_of_form_null h kf (hnull kf)
  have hI := unitLinearizedTestPairing_eq_zero_of_form_null h kg (hnull kg)
  change unitLinearizedTestPairing (SobolevRealWeakSpace.toComplex h)
    (compactTestToSobolev 1 (CompactSchwartzTest.ofRealFunction f hf hfc)) = 0 at hR
  change unitLinearizedTestPairing (SobolevRealWeakSpace.toComplex h)
    (compactTestToSobolev 1 (CompactSchwartzTest.ofRealFunction g hg hgc)) = 0 at hI
  have hφ : compactTestToSobolev 1 φ =
      compactTestToSobolev 1 (CompactSchwartzTest.ofRealFunction f hf hfc) +
        Complex.I • compactTestToSobolev 1 (CompactSchwartzTest.ofRealFunction g hg hgc) := by
    conv_lhs => rw [compact_real_imag_decomposition φ]
    rw [compactTestToSobolev_add, compactTestToSobolev_smul]
  have hz : unitLinearizedTestPairing (SobolevRealWeakSpace.toComplex h)
      (compactTestToSobolev 1 φ) = 0 := by
    rw [hφ, unitLinearizedTestPairing_add, unitLinearizedTestPairing_smul, hR, hI]
    ring
  unfold unitLinearizedTestPairing at hz
  rw [compactTestToSobolev_zeroth] at hz
  simp only [Complex.ofReal_one, one_mul]
  linear_combination hz

/-- The radial real-form nullspace is zero, without any regularity assumption. -/
theorem pekarUnitLinearized_real_form_radial_kernel_trivial
    (h : SobolevRealWeakSpace 1)
    (hrad : ∀ U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3,
      orthogonalPullback U (h.val (SobolevMultiIndex.zero 1)) = h.val (SobolevMultiIndex.zero 1))
    (hnull : ∀ k : SobolevRealWeakSpace 1, unitLinearizedRealForm h k = 0) :
    h = 0 := by
  have hz := pekarUnitLinearized_weak_radial_kernel_trivial
    (SobolevRealWeakSpace.toComplex h)
    (SobolevRealWeakSpace.coordinate_ae_real h (SobolevMultiIndex.zero 1)) hrad
    (weakLaplacianEquation_of_unitLinearizedRealForm_null h hnull)
  apply Subtype.ext
  have hv := congrArg (fun g : SobolevWeakSpace 1 => g.val) hz
  exact hv

end Spatial.Analysis
