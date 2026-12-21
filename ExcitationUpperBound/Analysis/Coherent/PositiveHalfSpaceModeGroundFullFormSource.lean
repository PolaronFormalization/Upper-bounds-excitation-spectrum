import ExcitationUpperBound.Analysis.Coherent.PositiveHalfSpaceModeGroundPotentialCLM
import ExcitationUpperBound.Analysis.Riesz.RieszCoulombPolarization

/-! Exact decomposition of the original real L₊ source pairing into the
bounded fixed potential and the squared fixed-Q Riesz cross field. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma real_source_pair_algebra (a b c d : ℝ) :
    (⟪(a : ℂ) * (b : ℂ) + (2 : ℂ) * ((c : ℂ) * (d : ℂ)),
      (b : ℂ)⟫_ℂ).re =
      (⟪(a : ℂ) * (b : ℂ), (b : ℂ)⟫_ℂ).re + 2 * ((d * b) * c) := by
  have he : (a : ℂ) * (b : ℂ) + (2 : ℂ) * ((c : ℂ) * (d : ℂ)) =
      ((a * b + 2 * c * d : ℝ) : ℂ) := by
    push_cast
    ring
  have hleft : (⟪(a : ℂ) * (b : ℂ) + (2 : ℂ) * ((c : ℂ) * (d : ℂ)),
      (b : ℂ)⟫_ℂ).re = a * b ^ 2 + 2 * ((d * b) * c) := by
    rw [he, RCLike.inner_apply', Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hright : (⟪(a : ℂ) * (b : ℂ), (b : ℂ)⟫_ℂ).re = a * b ^ 2 := by
    rw [← Complex.ofReal_mul, RCLike.inner_apply', Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [hleft, hright]

theorem positiveHalfSpaceGround_full_source_pairing
    (h : SobolevRealWeakSpace 1) :
    let g := SobolevRealWeakSpace.toComplex h
    (⟪pekarUnitLinearizedSource g,
      g.val (SobolevMultiIndex.zero 1)⟫_ℂ).re =
      (⟪positiveHalfSpaceGroundPotentialCLM
          (g.val (SobolevMultiIndex.zero 1)),
        g.val (SobolevMultiIndex.zero 1)⟫_ℂ).re +
      8 * Real.pi * ‖positiveHalfSpaceGroundCrossFieldCLM g‖ ^ 2 := by
  dsimp only
  let g := SobolevRealWeakSpace.toComplex h
  let u := g.val (SobolevMultiIndex.zero 1)
  let ρ := sobolevCrossDensity pekarUnitChoquard g
  have hρ₁ : MemLp ρ 1 volume := sobolevCrossDensity_memLp_one pekarUnitChoquard g
  have hρ₃ : MemLp ρ 3 volume := sobolevCrossDensity_memLp_three pekarUnitChoquard g
  have hCi : Integrable (fun x => ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) volume :=
    integrable_realCoulombPairing_outer hρ₁ hρ₁ hρ₃
  have hVi : Integrable (fun x =>
      (⟪positiveHalfSpaceGroundPotentialCLM u x, u x⟫_ℂ).re) volume :=
    Complex.reCLM.integrable_comp
      (L2.integrable_inner (𝕜 := ℂ) (positiveHalfSpaceGroundPotentialCLM u) u)
  have hs : (⟪pekarUnitLinearizedSource g, u⟫_ℂ).re =
      ∫ x, (⟪pekarUnitLinearizedSource g x, u x⟫_ℂ).re := by
    rw [L2.inner_def]
    exact (integral_re (L2.integrable_inner (𝕜 := ℂ)
      (pekarUnitLinearizedSource g) u)).symm
  have hv : (⟪positiveHalfSpaceGroundPotentialCLM u, u⟫_ℂ).re =
      ∫ x, (⟪positiveHalfSpaceGroundPotentialCLM u x, u x⟫_ℂ).re := by
    rw [L2.inner_def]
    exact (integral_re (L2.integrable_inner (𝕜 := ℂ)
      (positiveHalfSpaceGroundPotentialCLM u) u)).symm
  have hpoint : (fun x => (⟪pekarUnitLinearizedSource g x, u x⟫_ℂ).re) =ᵐ[volume]
      (fun x => (⟪positiveHalfSpaceGroundPotentialCLM u x, u x⟫_ℂ).re +
        2 * (ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y)) := by
    filter_upwards [pekarUnitLinearizedSource_ae g,
      positiveHalfSpaceGroundPotentialCLM_ae u,
      SobolevRealWeakSpace.coordinate_ae_real h (SobolevMultiIndex.zero 1),
      pekarUnitChoquard_zeroth_ae] with x hsrc hV hu hQ
    change (u x).im = 0 at hu
    have hu' : u x = ((u x).re : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa only [Complex.ofReal_im] using hu
    have hpot : pekarUnitChoquardPotential x =
        (((pekarUnitChoquardPotential x).re : ℝ) : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa only [Complex.ofReal_im] using pekarUnitChoquardPotential_im x
    have hQ' : pekarUnitChoquardRepresentative x =
        (((pekarUnitChoquardRepresentative x).re : ℝ) : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa only [Complex.ofReal_im] using pekarUnitChoquardRepresentative_im x
    have hρx : ρ x = (pekarUnitChoquardRepresentative x).re * (u x).re := by
      dsimp only [ρ, sobolevCrossDensity, u, g]
      rw [hQ, hu', hQ']
      simp only [Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hC : pekarUnitLinearizedCoulomb g x =
        ((∫ y, ‖x - y‖⁻¹ * ρ y : ℝ) : ℂ) := by
      unfold pekarUnitLinearizedCoulomb
      exact coulombPotential_ofReal (ρ := ρ) x
    rw [hsrc, ← hV, hC, hu', hpot, hQ', hρx]
    change (⟪((pekarUnitChoquardPotential x).re : ℂ) * ((u x).re : ℂ) +
      (2 : ℂ) * (((∫ y, ‖x - y‖⁻¹ * ρ y : ℝ) : ℂ) *
        ((pekarUnitChoquardRepresentative x).re : ℂ)),
      ((u x).re : ℂ)⟫_ℂ).re = _
    exact real_source_pair_algebra _ _ _ _
  rw [hs, hv, integral_congr_ae hpoint,
    integral_add hVi (hCi.const_mul 2), integral_const_mul]
  have hfield := rieszRealDensityValue_norm_sq ρ hρ₁ hρ₃
  change ‖positiveHalfSpaceGroundCrossFieldCLM g‖ ^ 2 =
    (1 / (4 * Real.pi)) * realCoulombPairing ρ ρ at hfield
  unfold realCoulombPairing at hfield
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi] at hfield ⊢
  linarith

end Spatial.Analysis
