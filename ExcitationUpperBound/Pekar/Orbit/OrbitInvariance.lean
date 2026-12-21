import ExcitationUpperBound.Pekar.Orbit.OrbitUniqueness
import ExcitationUpperBound.Pekar.Translations.Translation

/-! The reverse orbit inclusion is proved from the actual functional's
phase and translation invariance, on the original H¹ and L² carriers. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

lemma sobolevCoulombDensity_unit_smul_ae (c : ℂ) (hc : ‖c‖ = 1) (u : SobolevWeakSpace 1) :
    sobolevCoulombDensity (c • u) =ᵐ[volume] sobolevCoulombDensity u := by
  filter_upwards [Lp.coeFn_smul c (u.val (SobolevMultiIndex.zero 1))] with x hx
  change ‖((c • u).val (SobolevMultiIndex.zero 1)) x‖ ^ 2 =
    ‖u.val (SobolevMultiIndex.zero 1) x‖ ^ 2
  change ‖(c • u.val (SobolevMultiIndex.zero 1)) x‖ ^ 2 = _
  rw [hx]
  change ‖c • (u.val (SobolevMultiIndex.zero 1) x)‖ ^ 2 = _
  rw [norm_smul, hc, one_mul]

lemma pekarElectronEnergy_unit_smul (c : ℂ) (hc : ‖c‖ = 1) (u : SobolevWeakSpace 1) :
    pekarElectronEnergy (c • u) = pekarElectronEnergy u := by
  have hfield : pekarDensityField (c • u) = pekarDensityField u :=
    pekarDensityField_eq_of_density_ae (sobolevCoulombDensity_unit_smul_ae c hc u)
  have hg : sobolevGradientNorm (c • u) = sobolevGradientNorm u := by
    unfold sobolevGradientNorm
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    change ‖c • u.val (sobolevFirstIndex j)‖ ^ 2 = ‖u.val (sobolevFirstIndex j)‖ ^ 2
    rw [norm_smul, hc, one_mul]
  unfold pekarElectronEnergy
  rw [hg, hfield]

/-- Every phase and translate of an actual normalized minimizer is again
an actual normalized minimizer. -/
theorem pekar_minimizer_phase_translation (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1)
    (θ : ℝ) (a : Spatial.EuclideanSpace3) :
    ‖(Complex.exp ((θ : ℂ) * Complex.I) • sobolevTranslation 1 a u).val
        (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 ∧
      pekarElectronEnergy (Complex.exp ((θ : ℂ) * Complex.I) • sobolevTranslation 1 a u) = pekarMassEnergy 1 := by
  have hc : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  constructor
  · change ‖Complex.exp ((θ : ℂ) * Complex.I) •
      (sobolevTranslation 1 a u).val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1
    rw [norm_smul, hc, one_mul, sobolevTranslation_zeroth, (lpTranslation 2 a).norm_map]
    exact hmass
  · rw [pekarElectronEnergy_unit_smul _ hc, pekarElectronEnergy_translation]
    exact henergy

/-- Relative to any actual normalized minimizer, the complete original
complex minimizer set is precisely its phase-translation orbit. -/
theorem pekar_minimizer_iff_translation_phase (u : SobolevWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy u = pekarMassEnergy 1) (v : SobolevWeakSpace 1) :
    (‖v.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 ∧ pekarElectronEnergy v = pekarMassEnergy 1) ↔
      ∃ (θ : ℝ) (a : Spatial.EuclideanSpace3),
        v = Complex.exp ((θ : ℂ) * Complex.I) • sobolevTranslation 1 a u := by
  constructor
  · rintro ⟨hm, he⟩
    exact pekar_minimizers_sobolev_translation_phase v u hm he hmass henergy
  · rintro ⟨θ, a, hv⟩
    rw [hv]
    exact pekar_minimizer_phase_translation u hmass henergy θ a

end Spatial.Analysis
