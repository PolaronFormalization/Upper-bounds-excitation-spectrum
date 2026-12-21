import ExcitationUpperBound.Pekar.VolterraEquation
import ExcitationUpperBound.Analysis.Translation.SpatialAffineMeasure

/-! The normalized radial profile is represented by an actual smooth L²
function on the original Euclidean space. No new function-space carrier. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace Spatial.Analysis

def pekarVolterraRepresentative (u : SobolevRealWeakSpace 1)
    (x : Spatial.EuclideanSpace3) : ℂ :=
  ((Real.sqrt (1 / (2 * Real.pi)) * pekarVolterraScale u ^ 2 : ℝ) : ℂ) *
    pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u)
      (pekarVolterraScale u • x + pekarMinimizerBarycenter u)

lemma pekarVolterraRepresentative_contDiff (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1) :
    ContDiff ℝ ∞ (pekarVolterraRepresentative u) := by
  have hs := (pekar_real_minimizer_smooth (SobolevRealWeakSpace.toComplex u) hmass henergy
    (SobolevRealWeakSpace.coordinate_ae_real u (SobolevMultiIndex.zero 1))).1
  have hscale : ContDiff ℝ ∞ (fun x : Spatial.EuclideanSpace3 => pekarVolterraScale u • x) :=
    (show ContDiff ℝ ∞ (fun _ : Spatial.EuclideanSpace3 => pekarVolterraScale u) from
      contDiff_const).smul contDiff_id
  have ha : ContDiff ℝ ∞ (fun x : Spatial.EuclideanSpace3 =>
      pekarVolterraScale u • x + pekarMinimizerBarycenter u) :=
    hscale.add contDiff_const
  exact contDiff_const.mul (hs.comp ha)

/-- The ordinary representative agrees pointwise with the scalar radial
profile, including the origin. -/
lemma pekarVolterraRepresentative_radial (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (x : Spatial.EuclideanSpace3) :
    pekarVolterraRepresentative u x = (pekarVolterraProfile u ‖x‖ : ℂ) := by
  have ht := pekarVolterraScale_pos u hmass henergy hpos
  have hr := congrFun (pekar_centered_real_profile u hmass henergy hpos)
    (pekarVolterraScale u • x)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hr
  have hi := pekarMinimizerRepresentative_im (SobolevRealWeakSpace.toComplex u) hmass
    (SobolevRealWeakSpace.coordinate_ae_real u (SobolevMultiIndex.zero 1)) hpos
    (pekarVolterraScale u • x + pekarMinimizerBarycenter u)
  have he : pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u)
      (pekarVolterraScale u • x + pekarMinimizerBarycenter u) =
      (pekarRadialElectronProfile u (pekarVolterraScale u * ‖x‖) : ℂ) := by
    apply Complex.ext
    · simpa only [Complex.ofReal_re] using hr
    · simpa only [Complex.ofReal_im] using hi
  unfold pekarVolterraRepresentative pekarVolterraProfile
  rw [he]
  push_cast
  ring

lemma pekarVolterraRepresentative_memLp_two (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) :
    MemLp (pekarVolterraRepresentative u) 2 (volume : Measure Spatial.EuclideanSpace3) := by
  let t := pekarVolterraScale u
  let b := pekarMinimizerBarycenter u
  have ht : t ≠ 0 := (pekarVolterraScale_pos u hmass henergy hpos).ne'
  have hψ : MemLp (pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u)) 2
      (volume : Measure Spatial.EuclideanSpace3) :=
    (Lp.memLp (u.val (SobolevMultiIndex.zero 1))).ae_eq
      (pekarMinimizerRepresentative_ae (SobolevRealWeakSpace.toComplex u) hmass henergy)
  have htrans : MemLp (fun x : Spatial.EuclideanSpace3 =>
      pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u) (x + b)) 2 volume := by
    simpa only [Function.comp_def, sub_neg_eq_add] using
      hψ.comp_measurePreserving (measurePreserving_spatialTranslation (-b))
  have hmap : MemLp (fun x : Spatial.EuclideanSpace3 =>
      pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u) (x + b)) 2
      (Measure.map (fun x : Spatial.EuclideanSpace3 => t • x) volume) := by
    rw [Measure.map_addHaar_smul (volume : Measure Spatial.EuclideanSpace3) ht]
    exact htrans.smul_measure ENNReal.ofReal_ne_top
  have hc := hmap.comp_of_map (measurable_const_smul t).aemeasurable
  have hA := hc.const_smul ((Real.sqrt (1 / (2 * Real.pi)) * t ^ 2 : ℝ) : ℂ)
  change MemLp (fun x : Spatial.EuclideanSpace3 =>
    ((Real.sqrt (1 / (2 * Real.pi)) * t ^ 2 : ℝ) : ℂ) *
      pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u) (t • x + b))
    2 (volume : Measure Spatial.EuclideanSpace3) at hA
  exact hA

end Spatial.Analysis
