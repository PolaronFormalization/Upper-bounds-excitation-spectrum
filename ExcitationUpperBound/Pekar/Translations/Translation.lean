import ExcitationUpperBound.Pekar.Functional.Functional
import ExcitationUpperBound.Analysis.Sobolev.SobolevTranslations
import ExcitationUpperBound.Analysis.Sobolev.SobolevOrderOneIndices

/-! Translation invariance of the exact Pekar functional, using the original
H¹ translations and ordinary Haar change of variables in the Coulomb pairing. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

private lemma coulomb_pairing_congr_ae {ρ σ : Spatial.EuclideanSpace3 → ℝ}
    (he : ρ =ᵐ[volume] σ) : realCoulombPairing ρ ρ = realCoulombPairing σ σ := by
  have hi (x : Spatial.EuclideanSpace3) : (∫ y, ‖x - y‖⁻¹ * ρ y) =
      ∫ y, ‖x - y‖⁻¹ * σ y :=
    integral_congr_ae (he.mono (fun y hy => congrArg (fun r : ℝ => ‖x - y‖⁻¹ * r) hy))
  apply integral_congr_ae
  filter_upwards [he] with x hx
  change ρ x * (∫ y, ‖x - y‖⁻¹ * ρ y) = σ x * ∫ y, ‖x - y‖⁻¹ * σ y
  rw [hx, hi]

private lemma coulomb_pairing_translate (a : Spatial.EuclideanSpace3)
    (ρ : Spatial.EuclideanSpace3 → ℝ) :
    realCoulombPairing (fun x => ρ (x - a)) (fun x => ρ (x - a)) = realCoulombPairing ρ ρ := by
  have ht (F : Spatial.EuclideanSpace3 → ℝ) : (∫ x, F (x - a)) = ∫ x, F x := by
    apply (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) a).integral_comp
    simpa only [Homeomorph.coe_addRight, sub_eq_add_neg] using
      (Homeomorph.addRight (-a)).measurableEmbedding
  have hi (x : Spatial.EuclideanSpace3) : (∫ y, ‖x - y‖⁻¹ * ρ (y - a)) =
      ∫ y, ‖(x - a) - y‖⁻¹ * ρ y := by
    have h := ht (fun y => ‖(x - a) - y‖⁻¹ * ρ y)
    have he (y : Spatial.EuclideanSpace3) : (x - a) - (y - a) = x - y := by abel
    simpa only [he] using h
  unfold realCoulombPairing
  calc
    _ = ∫ x, ρ (x - a) * ∫ y, ‖(x - a) - y‖⁻¹ * ρ y := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => congrArg (fun r : ℝ => ρ (x - a) * r) (hi x))
    _ = _ := ht (fun x => ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y)

lemma pekarDensityField_translation_norm_sq (a : Spatial.EuclideanSpace3)
    (u : SobolevWeakSpace 1) :
    ‖pekarDensityField (sobolevTranslation 1 a u)‖ ^ 2 = ‖pekarDensityField u‖ ^ 2 := by
  have hρ : sobolevCoulombDensity (sobolevTranslation 1 a u) =ᵐ[volume]
      (fun x => sobolevCoulombDensity u (x - a)) := by
    filter_upwards [lpTranslation_ae 2 a (u.val (SobolevMultiIndex.zero 1))] with x hx
    change ‖lpTranslation 2 a (u.val (SobolevMultiIndex.zero 1)) x‖^2 =
      ‖u.val (SobolevMultiIndex.zero 1) (x - a)‖^2
    rw [hx]
  unfold pekarDensityField
  rw [rieszRealDensityValue_norm_sq, rieszRealDensityValue_norm_sq,
    coulomb_pairing_congr_ae hρ, coulomb_pairing_translate]

lemma pekarElectronEnergy_translation (a : Spatial.EuclideanSpace3)
    (u : SobolevWeakSpace 1) :
    pekarElectronEnergy (sobolevTranslation 1 a u) = pekarElectronEnergy u := by
  have hg : sobolevGradientNorm (sobolevTranslation 1 a u) = sobolevGradientNorm u := by
    unfold sobolevGradientNorm
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [sobolevTranslation_coordinate, (lpTranslation 2 a).norm_map]
  unfold pekarElectronEnergy
  rw [hg, pekarDensityField_translation_norm_sq]

end Spatial.Analysis
