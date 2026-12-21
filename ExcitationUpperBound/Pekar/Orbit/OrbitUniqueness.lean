import ExcitationUpperBound.Pekar.Radial.RadialUniqueness
import ExcitationUpperBound.Pekar.ConstantPhaseConclusion
import ExcitationUpperBound.Analysis.Sobolev.SobolevTranslations

/-! Arbitrary original complex normalized minimizers differ by one
translation and one constant phase, on their actual L² classes and ordinary
representatives. No competing choice of a reference minimizer is made. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

lemma pekar_real_minimizers_representative_translate (u v : SobolevRealWeakSpace 1)
    (hmassu : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyu : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hposu : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (hmassv : ‖v.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyv : pekarElectronEnergy (SobolevRealWeakSpace.toComplex v) = pekarMassEnergy 1)
    (hposv : ∀ᵐ x ∂volume, 0 ≤ (v.val (SobolevMultiIndex.zero 1) x).re)
    (x : Spatial.EuclideanSpace3) :
    pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u) x =
      pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex v)
        (x - (pekarMinimizerBarycenter u - pekarMinimizerBarycenter v)) := by
  have he := congrFun (pekarMinimizerRepresentative_centered_eq u v
    hmassu henergyu hposu hmassv henergyv hposv) (x - pekarMinimizerBarycenter u)
  have hx : x - pekarMinimizerBarycenter u + pekarMinimizerBarycenter v =
      x - (pekarMinimizerBarycenter u - pekarMinimizerBarycenter v) := by abel
  simpa only [sub_add_cancel, hx] using he

lemma pekar_real_minimizers_translate (u v : SobolevRealWeakSpace 1)
    (hmassu : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyu : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hposu : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re)
    (hmassv : ‖v.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyv : pekarElectronEnergy (SobolevRealWeakSpace.toComplex v) = pekarMassEnergy 1)
    (hposv : ∀ᵐ x ∂volume, 0 ≤ (v.val (SobolevMultiIndex.zero 1) x).re) :
    u.val (SobolevMultiIndex.zero 1) =
      lpTranslation 2 (pekarMinimizerBarycenter u - pekarMinimizerBarycenter v)
        (v.val (SobolevMultiIndex.zero 1)) := by
  let a := pekarMinimizerBarycenter u - pekarMinimizerBarycenter v
  have hv := (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) a).quasiMeasurePreserving.ae
      (pekarMinimizerRepresentative_ae (SobolevRealWeakSpace.toComplex v) hmassv henergyv)
  apply Lp.ext
  filter_upwards [pekarMinimizerRepresentative_ae (SobolevRealWeakSpace.toComplex u) hmassu henergyu,
    lpTranslation_ae 2 a (v.val (SobolevMultiIndex.zero 1)), hv] with x hx ht hy
  change u.val (SobolevMultiIndex.zero 1) x =
    (lpTranslation 2 a (v.val (SobolevMultiIndex.zero 1))) x
  change v.val (SobolevMultiIndex.zero 1) (x - a) =
    pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex v) (x - a) at hy
  change u.val (SobolevMultiIndex.zero 1) x =
    pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex u) x at hx
  rw [hx, ht, hy]
  exact pekar_real_minimizers_representative_translate u v hmassu henergyu hposu hmassv henergyv hposv x

/-- The exact orbit relation for any two original complex minimizers. -/
theorem pekar_minimizers_translation_phase (u v : SobolevWeakSpace 1)
    (hmassu : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyu : pekarElectronEnergy u = pekarMassEnergy 1)
    (hmassv : ‖v.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyv : pekarElectronEnergy v = pekarMassEnergy 1) :
    ∃ (θ : ℝ) (a : Spatial.EuclideanSpace3),
      u.val (SobolevMultiIndex.zero 1) =
        Complex.exp ((θ : ℂ) * Complex.I) • lpTranslation 2 a (v.val (SobolevMultiIndex.zero 1)) ∧
      ∀ x, pekarMinimizerRepresentative u x =
        Complex.exp ((θ : ℂ) * Complex.I) * pekarMinimizerRepresentative v (x - a) := by
  obtain ⟨ru, θu, hmu, heu, hpu, hru, hcu, hfu⟩ :=
    exists_pekar_minimizer_constant_phase u hmassu henergyu
  obtain ⟨rv, θv, hmv, hev, hpv, hrv, hcv, hfv⟩ :=
    exists_pekar_minimizer_constant_phase v hmassv henergyv
  have hposru : ∀ᵐ x ∂volume, 0 ≤ (ru.val (SobolevMultiIndex.zero 1) x).re := by
    filter_upwards [pekarMinimizerRepresentative_ae (SobolevRealWeakSpace.toComplex ru) hmu heu] with x hx
    change ru.val (SobolevMultiIndex.zero 1) x =
      pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex ru) x at hx
    rw [hx]
    exact (hpu x).le
  have hposrv : ∀ᵐ x ∂volume, 0 ≤ (rv.val (SobolevMultiIndex.zero 1) x).re := by
    filter_upwards [pekarMinimizerRepresentative_ae (SobolevRealWeakSpace.toComplex rv) hmv hev] with x hx
    change rv.val (SobolevMultiIndex.zero 1) x =
      pekarMinimizerRepresentative (SobolevRealWeakSpace.toComplex rv) x at hx
    rw [hx]
    exact (hpv x).le
  let a := pekarMinimizerBarycenter ru - pekarMinimizerBarycenter rv
  have htrans := pekar_real_minimizers_translate ru rv hmu heu hposru hmv hev hposrv
  have hphase : Complex.exp (((θu - θv : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((θv : ℂ) * Complex.I) = Complex.exp ((θu : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    apply congrArg Complex.exp
    push_cast
    ring
  refine ⟨θu - θv, a, ?_, ?_⟩
  · rw [hcu, hcv, (lpTranslation 2 a).map_smul, smul_smul, hphase, htrans]
  · intro x
    rw [hfu, hfv]
    have ht := pekar_real_minimizers_representative_translate ru rv hmu heu hposru hmv hev hposrv x
    rw [ht, ← mul_assoc, hphase]

/-- The same orbit identity holds in the existing H¹ graph, by uniqueness
of weak derivatives of its zeroth L² class. -/
theorem pekar_minimizers_sobolev_translation_phase (u v : SobolevWeakSpace 1)
    (hmassu : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyu : pekarElectronEnergy u = pekarMassEnergy 1)
    (hmassv : ‖v.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyv : pekarElectronEnergy v = pekarMassEnergy 1) :
    ∃ (θ : ℝ) (a : Spatial.EuclideanSpace3),
      u = Complex.exp ((θ : ℂ) * Complex.I) • sobolevTranslation 1 a v := by
  obtain ⟨θ, a, hclass, _⟩ := pekar_minimizers_translation_phase u v hmassu henergyu hmassv henergyv
  refine ⟨θ, a, ?_⟩
  apply sobolevWeakSpace_zeroth_injective 1
  change u.val (SobolevMultiIndex.zero 1) =
    Complex.exp ((θ : ℂ) * Complex.I) • (sobolevTranslation 1 a v).val (SobolevMultiIndex.zero 1)
  rw [sobolevTranslation_zeroth]
  exact hclass

end Spatial.Analysis
