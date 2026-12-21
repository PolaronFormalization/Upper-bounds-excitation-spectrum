import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelBootstrap
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderRestriction
import ExcitationUpperBound.Analysis.Sobolev.SobolevAllOrderRepresentative

/-! Actual weak L₊ null vectors of the original real H¹ class gain every
Sobolev order and a smooth real representative, by the proved source
bootstrap. No smoothness premise is imposed on the kernel vector. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace Spatial.Analysis

theorem exists_unitLinearized_even_order
    (h : SobolevWeakSpace 1)
    (hr : ∀ᵐ x ∂volume, (h.val (SobolevMultiIndex.zero 1) x).im = 0)
    (hw : WeakLaplacianEquation 1 (h.val (SobolevMultiIndex.zero 1)) (pekarUnitLinearizedSource h)) :
    ∀ n : ℕ, ∃ v : SobolevWeakSpace (2 * n + 2),
      v.val (SobolevMultiIndex.zero (2 * n + 2)) = h.val (SobolevMultiIndex.zero 1) := by
  intro n
  induction n with
  | zero =>
    simpa only [Nat.mul_zero, Nat.zero_add] using exists_sobolev_two_of_unit_linearized_weak h hw
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨f, hf⟩ := exists_unitLinearizedSource_order (m := 2 * n + 2) (by omega) h hr v hv
    have hweak : WeakLaplacianEquation 1 (h.val (SobolevMultiIndex.zero 1))
        (f.val (SobolevMultiIndex.zero (2 * n + 2))) := by rw [hf]; exact hw
    obtain ⟨g, hg, _⟩ := exists_sobolevWeakSpace_of_weakLaplacianEquation 1 (by norm_num)
      (h.val (SobolevMultiIndex.zero 1)) f hweak
    have hidx : 2 * n + 2 + 2 = 2 * (n + 1) + 2 := by omega
    change ∃ v : SobolevWeakSpace (2 * (n + 1) + 2),
      v.val (SobolevMultiIndex.zero (2 * (n + 1) + 2)) = h.val (SobolevMultiIndex.zero 1)
    rw [← hidx]
    exact ⟨g, hg⟩

theorem exists_unitLinearized_all_orders
    (h : SobolevWeakSpace 1)
    (hr : ∀ᵐ x ∂volume, (h.val (SobolevMultiIndex.zero 1) x).im = 0)
    (hw : WeakLaplacianEquation 1 (h.val (SobolevMultiIndex.zero 1)) (pekarUnitLinearizedSource h))
    (m : ℕ) : ∃ v : SobolevWeakSpace m, v.val (SobolevMultiIndex.zero m) = h.val (SobolevMultiIndex.zero 1) := by
  obtain ⟨v, hv⟩ := exists_unitLinearized_even_order h hr hw m
  obtain ⟨w, hw⟩ := exists_sobolevWeakSpace_of_order_le (n := m) (m := 2 * m + 2) (by omega) v
  exact ⟨w, hw.trans hv⟩

/-- Smoothness and reality of an actual weak null vector are conclusions. -/
theorem exists_unitLinearized_smooth_real
    (h : SobolevWeakSpace 1)
    (hr : ∀ᵐ x ∂volume, (h.val (SobolevMultiIndex.zero 1) x).im = 0)
    (hw : WeakLaplacianEquation 1 (h.val (SobolevMultiIndex.zero 1)) (pekarUnitLinearizedSource h)) :
    ∃ P : Spatial.EuclideanSpace3 → ℝ, ContDiff ℝ ∞ P ∧
      h.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (P x : ℂ)) := by
  obtain ⟨φ, hφae, hφ, _⟩ := exists_smooth_representative_of_all_sobolev_orders
    (h.val (SobolevMultiIndex.zero 1)) (exists_unitLinearized_all_orders h hr hw)
  have him : (fun x => (φ x).im) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
    filter_upwards [hφae, hr] with x hx hy
    rw [hx]
    exact hy
  have himzero : ∀ x, (φ x).im = 0 := fun x =>
    congrFun (continuous_eq_of_ae_eq_volume (Complex.continuous_im.comp hφ.continuous) continuous_const him) x
  refine ⟨fun x => (φ x).re, Complex.reCLM.contDiff.comp hφ, ?_⟩
  filter_upwards [hφae] with x hx
  rw [← hx]
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using himzero x

end Spatial.Analysis
