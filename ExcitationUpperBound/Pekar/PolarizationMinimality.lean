import ExcitationUpperBound.Pekar.PolarizationInteraction
import ExcitationUpperBound.Pekar.Functional.MassInfimum

/-! Minimality forces the actual finite polarization defect to vanish.
The squared-density identification is proved from the original H¹ values;
mass and kinetic preservation are the previously verified graph statements. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Spatial.Analysis

private lemma max_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (max a b) ^ 2 = max (a ^ 2) (b ^ 2) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right ((sq_le_sq₀ ha hb).mpr h)]
  · rw [max_eq_left h, max_eq_left ((sq_le_sq₀ hb ha).mpr h)]

private lemma min_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (min a b) ^ 2 = min (a ^ 2) (b ^ 2) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left ((sq_le_sq₀ ha hb).mpr h)]
  · rw [min_eq_right h, min_eq_right ((sq_le_sq₀ hb ha).mpr h)]

lemma real_coulombPairing_congr_ae {ρ σ : Spatial.EuclideanSpace3 → ℝ}
    (he : ρ =ᵐ[volume] σ) :
    (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) =
      ∫ x, σ x * ∫ y, ‖x - y‖⁻¹ * σ y := by
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]

theorem sobolevNormalPolarization_density_ae
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (u : SobolevRealWeakSpace 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) :
    sobolevCoulombDensity (SobolevRealWeakSpace.toComplex (sobolevNormalPolarization n hn u))
      =ᵐ[volume] halfSpacePolarization n 0 (sobolevCoulombDensity (SobolevRealWeakSpace.toComplex u)) := by
  let U := normalReflection n
  have hreal := SobolevRealWeakSpace.coordinate_ae_real u (SobolevMultiIndex.zero 1)
  have hrealR := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae hreal
  have hposR := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae hpos
  filter_upwards [sobolevNormalPolarization_zeroth_ae n hn u,
    hreal, hrealR, hpos, hposR] with x hp hi hj ha hb
  have he : halfSpaceReflection n 0 x = U x := by
    simp only [halfSpaceReflection_apply, zero_smul, sub_zero, add_zero]
    rfl
  have hx : u.val (SobolevMultiIndex.zero 1) x =
      ((u.val (SobolevMultiIndex.zero 1) x).re : ℂ) := by
    apply Complex.ext <;> simp [hi]
  have hy : u.val (SobolevMultiIndex.zero 1) (U x) =
      ((u.val (SobolevMultiIndex.zero 1) (U x)).re : ℂ) := by
    apply Complex.ext <;> simp [hj]
  change ‖(sobolevNormalPolarization n hn u).val (SobolevMultiIndex.zero 1) x‖ ^ 2 = _
  rw [hp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold halfSpacePolarization sobolevCoulombDensity
  simp only [SobolevRealWeakSpace.toComplex_coordinate, he]
  split_ifs
  · rw [hx, hy, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    simp only [Complex.ofReal_re]
    exact max_sq_of_nonneg ha hb
  · rw [hx, hy, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    simp only [Complex.ofReal_re]
    exact min_sq_of_nonneg ha hb

theorem pekar_minimizer_normal_polarization_defect_zero
    (n : Spatial.EuclideanSpace3) (hn : ‖n‖ = 1) (u : SobolevRealWeakSpace 1)
    (hmass : ‖u.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : pekarElectronEnergy (SobolevRealWeakSpace.toComplex u) = pekarMassEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (SobolevMultiIndex.zero 1) x).re) :
    (∫ x in affinePositiveHalfSpace n 0, ∫ y in affinePositiveHalfSpace n 0,
      pekarPolarizationInteractionDefect n 0
        (sobolevCoulombDensity (SobolevRealWeakSpace.toComplex u)) (x, y)) = 0 := by
  let f := SobolevRealWeakSpace.toComplex u
  let P := sobolevNormalPolarization n hn u
  let p := SobolevRealWeakSpace.toComplex P
  let ρ := sobolevCoulombDensity f
  let σ := halfSpacePolarization n 0 ρ
  have hρ : Measurable ρ :=
    (Lp.stronglyMeasurable (f.val (SobolevMultiIndex.zero 1))).measurable.norm.pow_const 2
  have h₁ : MemLp ρ 1 volume := sobolevCoulombDensity_memLp_one f
  have h₃ : MemLp ρ 3 volume := sobolevCoulombDensity_memLp_three f
  have hmassP : ‖p.val (SobolevMultiIndex.zero 1)‖ ^ 2 = 1 :=
    (sobolevNormalPolarization_mass n hn u).trans hmass
  have hmin : pekarMassEnergy 1 ≤ pekarElectronEnergy p := pekarMassEnergy_le hmassP
  have hkin : sobolevGradientNorm p = sobolevGradientNorm f :=
    sobolevNormalPolarization_gradientNorm n hn u
  have hρP : sobolevCoulombDensity p =ᵐ[volume] σ :=
    sobolevNormalPolarization_density_ae n hn u hpos
  have hpair := real_coulombPairing_congr_ae hρP
  have hpE := pekarElectronEnergy_eq_coulomb p
  have hfE := pekarElectronEnergy_eq_coulomb f
  rw [hkin, hpair] at hpE
  have hmono := real_coulombPairing_le_polarization n hn 0 hρ h₁ h₃
  have hdiff := real_coulombPairing_polarization_difference n hn 0 hρ h₁ h₃
  have hcoef : 0 < (1 / (4 * Real.pi) : ℝ) := by positivity
  have hsame : (∫ x, σ x * ∫ y, ‖x - y‖⁻¹ * σ y) =
      ∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y := by
    change pekarElectronEnergy f = pekarMassEnergy 1 at henergy
    dsimp only [σ] at *
    apply le_antisymm
    · by_contra hnot
      have hlt : (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) <
          ∫ x, halfSpacePolarization n 0 ρ x *
            ∫ y, ‖x - y‖⁻¹ * halfSpacePolarization n 0 ρ y := lt_of_not_ge hnot
      have hp := mul_pos hcoef (sub_pos.mpr hlt)
      nlinarith [hmin, hpE, hfE, henergy, hp]
    · exact hmono
  change (∫ x in affinePositiveHalfSpace n 0, ∫ y in affinePositiveHalfSpace n 0,
    pekarPolarizationInteractionDefect n 0 ρ (x, y)) = 0
  change (∫ x, σ x * ∫ y, ‖x - y‖⁻¹ * σ y) -
    (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) = _ at hdiff
  rw [hsame, sub_self] at hdiff
  linarith

end Spatial.Analysis
