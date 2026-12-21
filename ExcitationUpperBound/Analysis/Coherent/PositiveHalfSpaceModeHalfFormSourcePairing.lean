import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfFormSource
import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeHalfFormLocal
import ExcitationUpperBound.Analysis.Potential.CoulombPairingSymmetry

/-! The source term of the actual compact odd real H¹ form is the real
potential quadratic term plus twice the ordinary signed Coulomb pairing. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma real_source_inner_algebra (a b c d : ℝ) :
    (⟪(a : ℂ) * (b : ℂ) + (2 : ℂ) * ((c : ℂ) * (d : ℂ)),
      (b : ℂ)⟫_ℂ).re = a * b ^ 2 + 2 * ((d * b) * c) := by
  have he : (a : ℂ) * (b : ℂ) + (2 : ℂ) * ((c : ℂ) * (d : ℂ)) =
      ((a * b + 2 * c * d : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, RCLike.inner_apply', Complex.conj_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

theorem positiveHalfSpaceOddRealSobolev_source_pairing
    (n : Spatial.EuclideanSpace3) (φ : HalfSpaceCompactTest n) :
    (⟪pekarUnitLinearizedSource
        (SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ)),
      (SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ)).val
        (SobolevMultiIndex.zero 1)⟫_ℂ).re =
      (∫ x, (pekarUnitChoquardPotential x).re *
        (positiveHalfSpaceOddRealCore n φ x) ^ 2) +
      2 * (∫ x, positiveHalfSpaceOddCoreDensity n φ x *
        ∫ y, ‖x - y‖⁻¹ * positiveHalfSpaceOddCoreDensity n φ y) := by
  let g := SobolevRealWeakSpace.toComplex (positiveHalfSpaceOddRealSobolev n φ)
  let F := positiveHalfSpaceOddRealCore n φ
  let ρ := positiveHalfSpaceOddCoreDensity n φ
  have hρ₁ := positiveHalfSpaceOddCoreDensity_memLp_one n φ
  have hρ₃ := positiveHalfSpaceOddCoreDensity_memLp_three n φ
  have hVcont : Continuous (fun x => (pekarUnitChoquardPotential x).re * F x ^ 2) :=
    (Complex.continuous_re.comp pekarUnitChoquardPotential_continuous).mul
      ((positiveHalfSpaceOddRealCore_smooth n φ).continuous.pow 2)
  have hVi : Integrable (fun x => (pekarUnitChoquardPotential x).re * F x ^ 2) volume :=
    hVcont.integrable_of_hasCompactSupport (by
      have hs : HasCompactSupport (fun x => F x ^ 2) :=
        (positiveHalfSpaceOddRealCore_compact n φ).comp_left
          (g := fun v : ℝ => v ^ 2) (by norm_num)
      exact hs.mul_left)
  have hCi : Integrable (fun x => ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) volume := by
    have hi := (integrable_real_coulombPairing hρ₁ hρ₁ hρ₃).integral_prod_left
    convert hi using 1
    funext x
    exact (integral_const_mul _ _).symm
  have hinner : (⟪pekarUnitLinearizedSource g,
      g.val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
      ∫ x, ((⟪pekarUnitLinearizedSource g x,
        g.val (SobolevMultiIndex.zero 1) x⟫_ℂ).re) := by
    rw [L2.inner_def]
    exact (integral_re (L2.integrable_inner (𝕜 := ℂ)
      (pekarUnitLinearizedSource g) (g.val (SobolevMultiIndex.zero 1)))).symm
  rw [hinner]
  have hpoint : (fun x => (⟪pekarUnitLinearizedSource g x,
        g.val (SobolevMultiIndex.zero 1) x⟫_ℂ).re) =ᵐ[volume]
      (fun x => (pekarUnitChoquardPotential x).re * F x ^ 2 +
        2 * (ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y)) := by
    filter_upwards [pekarUnitLinearizedSource_ae g,
      positiveHalfSpaceOddRealSobolev_zeroth_ae n φ] with x hs hf
    rw [hs, hf, positiveHalfSpaceOddRealSobolev_coulomb_real n φ x,
      pekarUnitChoquardPotential_radial_real,
      pekarUnitChoquardRepresentative_radial_profile]
    have hρx : ρ x = pekarUnitChoquardRadialProfile ‖x‖ * F x := by
      dsimp only [ρ, positiveHalfSpaceOddCoreDensity]
      rw [pekarUnitChoquardRepresentative_radial_profile, Complex.ofReal_re]
    rw [hρx]
    change (⟪(pekarUnitChoquardRadialPotential ‖x‖ : ℂ) * (F x : ℂ) +
      (2 : ℂ) * (((∫ y, ‖x - y‖⁻¹ * ρ y : ℝ) : ℂ) *
        (pekarUnitChoquardRadialProfile ‖x‖ : ℂ)), (F x : ℂ)⟫_ℂ).re = _
    exact real_source_inner_algebra _ _ _ _
  rw [integral_congr_ae hpoint]
  rw [integral_add hVi (hCi.const_mul 2), integral_const_mul]

end Spatial.Analysis
