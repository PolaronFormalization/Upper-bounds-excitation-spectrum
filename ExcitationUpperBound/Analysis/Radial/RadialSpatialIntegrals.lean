import ExcitationUpperBound.Analysis.Translation.SpatialPolarIteratedIntegral

/-! The radial corollary of `lem:v5-lib-polar`, obtained from the audited
ordinary `(r,u,θ)` chart integrals. The angular factors are exactly `2` and
`2π`. No spherical measure or Riesz-kernel identity is introduced. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Spatial.Analysis

lemma norm_spatialPolarPoint {r u θ : ℝ} (hr : 0 < r)
    (hu : u ∈ Ioo (-1 : ℝ) 1) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    ‖spatialPolarPoint r u θ‖ = r := by
  have hp : euclideanTripleEquiv (r, u, θ) ∈ spatialPolarDomain := by
    change 0 < r ∧ -1 < u ∧ u < 1 ∧ -Real.pi < θ ∧ θ < Real.pi
    exact ⟨hr, hu.1, hu.2, hθ.1, hθ.2⟩
  exact norm_spatialPolarChart hp

private lemma angular_ennreal_constant :
    ENNReal.ofReal (4 * Real.pi) = (2 : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi) := by
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

private lemma angular_real_volume :
    (volume : Measure ℝ).real (Ioo (-Real.pi) Real.pi) = 2 * Real.pi := by
  change ((volume : Measure ℝ) (Ioo (-Real.pi) Real.pi)).toReal = _
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal
    (show 0 ≤ Real.pi - (-Real.pi) by linarith [Real.pi_pos])]
  ring

private lemma height_real_volume : (volume : Measure ℝ).real (Ioo (-1 : ℝ) 1) = 2 := by
  change ((volume : Measure ℝ) (Ioo (-1 : ℝ) 1)).toReal = _
  rw [Real.volume_Ioo]
  norm_num

private lemma lintegral_radial_angular (F : ℝ → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (∫⁻ u in Ioo (-1 : ℝ) 1, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal (r ^ 2) * F ‖spatialPolarPoint r u θ‖) =
      ENNReal.ofReal (4 * Real.pi) * (ENNReal.ofReal (r ^ 2) * F r) := by
  calc
    (∫⁻ u in Ioo (-1 : ℝ) 1, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (r ^ 2) * F ‖spatialPolarPoint r u θ‖) =
        ∫⁻ _u in Ioo (-1 : ℝ) 1, ∫⁻ _θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (r ^ 2) * F r := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro u hu
      dsimp only
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro θ hθ
      dsimp only
      rw [norm_spatialPolarPoint hr hu hθ]
    _ = _ := by
      rw [setLIntegral_const, setLIntegral_const, Real.volume_Ioo, Real.volume_Ioo]
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, angular_ennreal_constant]
      norm_num
      <;> ring

/-- Radial integration on actual three-dimensional volume for nonnegative
measurable functions, with the source's exact factor `4π`. -/
theorem lintegral_radial_spatial (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x : Spatial.EuclideanSpace3, F ‖x‖) =
      ENNReal.ofReal (4 * Real.pi) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * F r := by
  rw [lintegral_spatialPolarChart_eq_iterated
    (fun x : Spatial.EuclideanSpace3 => F ‖x‖) (hF.comp continuous_norm.measurable)]
  calc
    (∫⁻ r in Ioi (0 : ℝ), ∫⁻ u in Ioo (-1 : ℝ) 1,
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (r ^ 2) * F ‖spatialPolarPoint r u θ‖) =
        ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (4 * Real.pi) * (ENNReal.ofReal (r ^ 2) * F r) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      exact lintegral_radial_angular F hr
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma integral_radial_angular (F : ℝ → ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ u in Ioo (-1 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi,
      (r ^ 2 : ℝ) • F ‖spatialPolarPoint r u θ‖) =
      (4 * Real.pi : ℝ) • ((r ^ 2 : ℝ) • F r) := by
  calc
    (∫ u in Ioo (-1 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi,
        (r ^ 2 : ℝ) • F ‖spatialPolarPoint r u θ‖) =
        ∫ _u in Ioo (-1 : ℝ) 1, ∫ _θ in Ioo (-Real.pi) Real.pi,
          (r ^ 2 : ℝ) • F r := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      dsimp only
      apply setIntegral_congr_fun measurableSet_Ioo
      intro θ hθ
      dsimp only
      rw [norm_spatialPolarPoint hr hu hθ]
    _ = _ := by
      rw [setIntegral_const, setIntegral_const, angular_real_volume, height_real_volume,
        smul_smul]
      congr 1
      ring

/-- Radial integration for a complex function whose actual spatial representative
is integrable. The scalar integral uses ordinary real-line Lebesgue measure. -/
theorem integral_radial_spatial (F : ℝ → ℂ)
    (hF : Integrable (fun x : Spatial.EuclideanSpace3 => F ‖x‖) volume) :
    (∫ x : Spatial.EuclideanSpace3, F ‖x‖) =
      (4 * Real.pi : ℝ) • ∫ r in Ioi (0 : ℝ), (r ^ 2 : ℝ) • F r := by
  rw [integral_spatialPolarChart_eq_iterated _ hF]
  calc
    (∫ r in Ioi (0 : ℝ), ∫ u in Ioo (-1 : ℝ) 1,
        ∫ θ in Ioo (-Real.pi) Real.pi,
          (r ^ 2 : ℝ) • F ‖spatialPolarPoint r u θ‖) =
        ∫ r in Ioi (0 : ℝ), (4 * Real.pi : ℝ) • ((r ^ 2 : ℝ) • F r) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      exact integral_radial_angular F hr
    _ = _ := integral_smul _ _

end Spatial.Analysis
