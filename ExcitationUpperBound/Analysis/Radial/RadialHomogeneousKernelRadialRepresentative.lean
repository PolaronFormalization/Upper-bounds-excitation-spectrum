import ExcitationUpperBound.Analysis.Radial.RadialHomogeneousKernelAllOrders
import ExcitationUpperBound.Analysis.CompactTestOrthogonal

/-! Radiality of the smooth representative is derived from invariance of the
original L² class under actual orthogonal pullbacks. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

lemma smooth_real_representative_radial_of_pullback
    (h : Spatial.OnePhonon) (P : Spatial.EuclideanSpace3 → ℝ)
    (hP : Continuous P) (hh : h =ᵐ[volume] (fun x => (P x : ℂ)))
    (hrad : ∀ U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3,
      orthogonalPullback U h = h) :
    ∀ x y, ‖x‖ = ‖y‖ → P x = P y := by
  have hinv (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) :
      ∀ x, P (U x) = P x := by
    have htrans := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae hh
    have hae : (fun x => (P (U x) : ℂ)) =ᵐ[volume] (fun x => (P x : ℂ)) := by
      have hp := orthogonalPullback_ae U h
      rw [hrad U] at hp
      filter_upwards [htrans, hp, hh] with x hx hy hz
      exact hx.symm.trans (hy.symm.trans hz)
    have he := continuous_eq_of_ae_eq_volume
      (Complex.continuous_ofReal.comp (hP.comp U.continuous))
      (Complex.continuous_ofReal.comp hP) hae
    intro x
    apply Complex.ofReal_injective
    simpa only [Function.comp_apply] using congrFun he x
  intro x y hxy
  let U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3 :=
    (ℝ ∙ (x - y))ᗮ.reflection
  have hU : U x = y := Submodule.reflection_sub hxy
  simpa only [hU] using (hinv U x).symm

/-- Every actual real radial weak null vector has a smooth radial representative. -/
theorem exists_unitLinearized_smooth_radial
    (h : SobolevWeakSpace 1)
    (hr : ∀ᵐ x ∂volume, (h.val (SobolevMultiIndex.zero 1) x).im = 0)
    (hw : WeakLaplacianEquation 1 (h.val (SobolevMultiIndex.zero 1)) (pekarUnitLinearizedSource h))
    (hrad : ∀ U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3,
      orthogonalPullback U (h.val (SobolevMultiIndex.zero 1)) = h.val (SobolevMultiIndex.zero 1)) :
    ∃ P : Spatial.EuclideanSpace3 → ℝ, ContDiff ℝ ∞ P ∧
      (∀ x y, ‖x‖ = ‖y‖ → P x = P y) ∧
      h.val (SobolevMultiIndex.zero 1) =ᵐ[volume] (fun x => (P x : ℂ)) := by
  obtain ⟨P, hP, hh⟩ := exists_unitLinearized_smooth_real h hr hw
  exact ⟨P, hP, smooth_real_representative_radial_of_pullback _ P hP.continuous hh hrad, hh⟩

end Spatial.Analysis
